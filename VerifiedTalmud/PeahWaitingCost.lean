import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 4:3:6. Rabbi Shimon’s reasons for end-of-field peah include freeing the poor to gather elsewhere until completion.
MODEL: Assume a known completion time and a round trip to another field requiring fixed outward and return times. Measure the available gathering time without assigning wages.
-/
namespace Talmud.PeahWaitingCost
open Catalog

def test (v : Person) (o i r t : Nat) := v=«shimon-bar-yochai» ∧ (o+i+r≤t)

theorem criterion (o i r t : Nat) (h : test «shimon-bar-yochai» o i r t) :
    i≤t-(o+r) ∧ test «shimon-bar-yochai» o (t-(o+r)) r t := by
  simp [test] at * <;> grind

theorem boundary (o r t : Nat) :
    test «shimon-bar-yochai» o 1 r t ↔ o+r<t := by
  simp [test] at * <;> grind

end Talmud.PeahWaitingCost
