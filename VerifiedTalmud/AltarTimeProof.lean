import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 120b:1-2. The bird analogy faces an objection from priestly eligibility. A verse independently equates the time rules.
MODEL: Track support via either the unblocked analogy or the direct textual route.
-/
namespace Talmud.AltarTimeProof
open Catalog

def established (analogy objection verse : Prop) := analogy ∧ ¬objection ∨ verse

theorem criterion (a o v : Prop) :
    established a o v ∧ ¬established a o False ↔ v ∧ (¬a ∨ o) := by
  simp [established] at * <;> grind

theorem boundary (a o v : Prop) :
    (established a o v ↔ established a (¬o) v) ↔ ¬a ∨ v := by
  simp [established] at * <;> grind

end Talmud.AltarTimeProof
