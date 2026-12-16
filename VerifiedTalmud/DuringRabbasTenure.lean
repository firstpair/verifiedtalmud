import VerifiedTalmud.Catalog
/-! 64a:5. The preceding account gives twenty-two years. Count years from zero and count only calls by Rav Yosef for the practitioner to come to his home. A hypothetical count beginning only after the tenure satisfies the account. This does not assert a later call occurred. -/
namespace Talmud.DuringRabbasTenure
open Catalog

def words : List String := ["כל", "הנך", "שני", "דמלך", "רבה", "אפילו", "אומנא", "לביתיה", "לא", "קרא:"]

abbrev restraint340 (visits : Nat → Nat) := ∀ year, year < 22 → visits year = 0

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 10 = ["כל", "הנך", "שני", "דמלך", "רבה", "אפילו", "אומנא", "לביתיה", "לא", "קרא:"]) ∧
    (∀ v, restraint340 v → v 21 = 0) := by
  refine ⟨by decide, ?_⟩
  intro v h; exact h 21 (by decide)

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 5 = ["כל", "הנך", "שני", "דמלך", "רבה"]) ∧
    (∃ v, restraint340 v ∧ v 22 = 1) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun y => if y < 22 then 0 else 1, ?_, by decide⟩; intro y hy; simp [hy]

end Talmud.DuringRabbasTenure
