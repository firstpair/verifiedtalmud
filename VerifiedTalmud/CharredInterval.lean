import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 106a:6-7. Rava locates the disagreement with Rabbi Shimon at charring before ash.
MODEL: Use ordered cutoffs for loss of form and ash. Begin with an otherwise qualifying case and end each rule at its cutoff.
-/
namespace Talmud.CharredInterval
open Catalog

def test (v : Person) (lost ash now : Nat) := v=«shimon-bar-yochai» ∧ lost≤ash ∧ now<lost

def attribution7 : List String := ["מאי", "בינייהו", "אמר", "רבא", "איכא", "בינייהו", "דשוייה", "חרוכא:"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution7.drop 2).take 3 = ["אמר", "רבא", "איכא"]) else
  false

theorem criterion (l a n : Nat) (h : l≤a) :
    (participant «rava» = true) ∧
    ((n<a ∧ ¬test «shimon-bar-yochai» l a n) ↔ l≤n ∧ n<a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (l a : Nat) (h : l≤a) :
    (participant «rava» = true) ∧
    ((∃ n, n<a ∧ ¬test «shimon-bar-yochai» l a n) ↔ l<a) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨n,k⟩
    rw [(criterion l a n h).2] at k
    omega
  · intro x
    exact ⟨l,x,by simp [test]⟩

end Talmud.CharredInterval
