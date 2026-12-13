import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 11a:5. Platform status and two inferences in §§2–5. Follow the attributed three positions as identified in the English gloss on §2.
MODEL: Only presumptions based on platform membership.
-/
namespace Talmud.PlatformEvidence
open Catalog

def evidence (v : Person) (lineage tithe : Prop) :=
  (lineage ↔ v≠«rabbi-meir») ∧ (tithe ↔ v=«rabbi-hanina-b-antigonos»)

theorem middle (l t : Prop) (h : evidence «rabbi-yose-b-chalafta» l t) :
    ¬evidence «rabbi-meir» l t ∧ ¬evidence «rabbi-hanina-b-antigonos» l t := by
  simp [evidence, «rabbi-meir», «rabbi-yose-b-chalafta», «rabbi-hanina-b-antigonos»] at *; grind

theorem range (l t : Prop) :
    (evidence «rabbi-meir» l t ∨ evidence «rabbi-yose-b-chalafta» l t ∨
      evidence «rabbi-hanina-b-antigonos» l t) ↔ (t → l) := by
  simp [evidence, «rabbi-meir», «rabbi-yose-b-chalafta», «rabbi-hanina-b-antigonos»]; grind

end Talmud.PlatformEvidence
