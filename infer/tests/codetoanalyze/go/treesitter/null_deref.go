// Copyright (c) Facebook, Inc. and its affiliates.
//
// This source code is licensed under the MIT license found in the
// LICENSE file in the root directory of this source tree.

package main

// Node is a simple linked list node.
type Node struct {
	Value int
	Next  *Node
}

// safeRead reads Value from a non-nil node — no bug.
func safeRead(n *Node) int {
	if n == nil {
		return 0
	}
	return n.Value
}

// unsafeRead dereferences without nil check — Pulse should flag this.
func unsafeRead(n *Node) int {
	return n.Value
}

// buildList constructs a small list and reads it safely.
func buildList() int {
	head := &Node{Value: 42, Next: nil}
	return safeRead(head)
}

// mayReturnNil returns nil on the error path.
func mayReturnNil(ok bool) *Node {
	if ok {
		return &Node{Value: 1}
	}
	return nil
}

// callerDerefsMaybeNil dereferences the result without checking — bug.
func callerDerefsMaybeNil() int {
	n := mayReturnNil(false)
	return n.Value // null deref: mayReturnNil(false) returns nil
}

// loopSum sums 1..n using a for loop.
func loopSum(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum += i
	}
	return sum
}

// rangeExample iterates a slice (modeled as single iteration).
func rangeExample(values []int) int {
	total := 0
	for _, v := range values {
		total += v
	}
	return total
}

// switchExample demonstrates a switch statement.
func switchExample(x int) string {
	switch x {
	case 0:
		return "zero"
	case 1:
		return "one"
	default:
		return "other"
	}
}

// goroutineDeref spawns an anonymous goroutine that dereferences a nil pointer.
func goroutineDeref(ch chan int) {
	n := mayReturnNil(false)
	go func() {
		// Pulse should detect this null dereference inside the goroutine body.
		ch <- n.Value
	}()
}

// deferExample defers cleanup; args are evaluated at the defer site.
func deferExample(n *Node) int {
	defer safeRead(n)
	return unsafeRead(n) // null deref if n is nil
}

// channelSend models a channel send for Pulse data-flow.
func channelSend(ch chan int, n *Node) {
	ch <- n.Value // null deref if n is nil
}

func main() {
	_ = buildList()
	_ = loopSum(10)
	_ = callerDerefsMaybeNil()
	ch := make(chan int, 1)
	goroutineDeref(ch)
	_ = deferExample(nil)
}
