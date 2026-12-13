import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:11. Two reports of Rabbi Yehoshua’s ruling extend disqualification to the whole or only the point touched.
MODEL: Restrict to the cited impurity comparison. Count equal portions with a nonempty touched part, without deciding the later hallah question.
-/
namespace Talmud.TouchAreaAccounts
open Catalog

def test (v : Person) (n t u : Nat) := 0<t ∧ t≤n ∧ (v=«rabbi-elazar-b-yehudah-of-bartota» ∧ u=n ∨ v=«rabbi-akiva» ∧ u=t)

theorem criterion (n t u : Nat) (q : test «rabbi-elazar-b-yehudah-of-bartota» n t u) :
    test «rabbi-akiva» n t u ↔ n=t := by
  simp [test,«rabbi-elazar-b-yehudah-of-bartota»,«rabbi-akiva»] at * <;> grind

theorem boundary (n t x y : Nat) (q : test «rabbi-elazar-b-yehudah-of-bartota» n t x) (r : test «rabbi-akiva» n t y) :
    x-y=n-t ∧ (y<x ↔ 0<n-t) := by
  simp [test,«rabbi-elazar-b-yehudah-of-bartota»,«rabbi-akiva»] at * <;> grind

end Talmud.TouchAreaAccounts
