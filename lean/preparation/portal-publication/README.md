# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Graham’s sumset avoidance question for gaps two and three

## Original statement

    For each integer $k\ge 3$, does every sequence $B$ satisfying the hypotheses admit an infinite sequence $A$ of positive integers such that
    $$2\le a_{i+1}-a_i\le 3\quad(i\ge 1),\qquad kA\cap B=\varnothing?$$
    Here $kA=\{a_{j_1}+\cdots+a_{j_k}:j_1,\ldots,j_k\ge 1\}$, and indices may repeat.

## Source or original work

    Erdős and Graham, Old and new problems and results in combinatorial number theory, printed page 18, the sentence asking about three or more summands after the two-summand avoidance result.

## Definitions and assumptions

    The sequence $B=(b_i)_{i\ge 1}$ is an infinite sequence of positive integers with $b_1\ge 5$ and $b_{i+1}\ge 2b_i$ for all $i\ge 1$. Write $A=(a_i)_{i\ge 1}$ and identify each sequence with its range when forming sumsets or intersections. The sequence $A$ may depend on $k$ and $B$.

## Source attribution

Authors: Paul Erdős, Ronald L. Graham

Location: Printed page 18 of the 1980 monograph, second paragraph, final sentence following the two-summand result.

Erdős and Graham asked about three or more summands. Bloom’s index credits Bollobás, Hegyvári and Jin with the three-summand counterexample. Land’s 2026 manuscript gives a counterexample for every number of summands at least three.

Previous manuscript commit: `7c61de7cff86a67a91d545d4c127a96d6154cf32`

## 中文题名

Erdős–Graham 关于间距为二或三的数列的和集避让问题

## 中文题面

对每个整数 $k\ge 3$，每个满足假设的数列 $B$ 是否都存在一个无限正整数数列 $A$，使得
$$2\le a_{i+1}-a_i\le 3\quad(i\ge 1),\qquad kA\cap B=\varnothing?$$
这里 $kA=\{a_{j_1}+\cdots+a_{j_k}:j_1,\ldots,j_k\ge 1\}$，下标允许重复。

## 中文假设

$B=(b_i)_{i\ge 1}$ 是无限正整数数列，满足 $b_1\ge 5$，且对所有 $i\ge 1$ 都有 $b_{i+1}\ge 2b_i$。记 $A=(a_i)_{i\ge 1}$。取和集或交集时用数列的值域。数列 $A$ 可以依赖于 $k$ 和 $B$。

## 中文来源说明

Erdős 与 Graham 所著《组合数论中的新旧问题和结果》印刷第 18 页，二重和集避让结果之后关于三项或更多项的问句。

## Mathematical value

This isolates the higher-sumset obstruction under the same gap and growth hypotheses that permit two-summand avoidance.

## 中文价值说明

在二重和集可避开的同一组间距和增长条件下，刻画增加项数带来的障碍。
