import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 127b:14-17. Yoḥanan’s order-sensitive credibility test reverses at customs.
MODEL: Restrict to opposed successive declarations in the ordinary case, excluding the distinguishing public designation discussed afterward.
-/
namespace Talmud.CustomsCredibility
open Catalog

def credible (v : Person) (customs sonFirst : Prop) :=
  v=«rabbi-yochanan-b-napacha» ∧ (customs↔sonFirst)

theorem flip (c s : Prop) :
    credible «rabbi-yochanan-b-napacha» c s ↔ credible «rabbi-yochanan-b-napacha» (¬c) (¬s) := by
  simp [credible] <;> grind

theorem missing :
    ¬∃ f : Prop → Prop, ∀ c s, credible «rabbi-yochanan-b-napacha» c s ↔ f s := by
  rintro ⟨f,h⟩; have a:=h True True; have b:=h False True; simp [credible] at a b; grind

end Talmud.CustomsCredibility
