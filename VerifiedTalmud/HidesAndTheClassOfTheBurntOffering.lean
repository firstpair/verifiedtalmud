import VerifiedTalmud.Catalog
/-! 103b:1–2. Compare the starting case with the class extension. Other requirements for entitlement remain fixed. Assume every burnt offering belongs to the higher class. This concerns the cited derivation, leaving other rules on particular hides open. -/
namespace Talmud.HidesAndTheClassOfTheBurntOffering
open Catalog

def paragraph1 : List String := ["לא", "יהו", "כהנים", "זכאין", "בעורה", "ת\"ל", "עור", "העולה", "מ\"מ"]
def paragraph2 : List String := ["עור", "העולה", "אין", "לי", "אלא", "עור", "העולה", "עורות", "קדשי", "קדשים", "מנין", "ת\"ל", "עור", "העולה", "אשר", "הקריב", "יכול", "שאני", "מרבה", "אף", "קדשים", "קלים", "ת\"ל", "עולה", "מה", "עולה", "קדשי", "קדשים", "אף", "כל", "קדשי", "קדשים"]

def words : List String := paragraph1 ++ paragraph2
abbrev covered70 (burnt high : Bool) := burnt || high

theorem textualCase (b h : Bool) :
    ((words.drop 11).take 9 = ["אין", "לי", "אלא", "עור", "העולה", "עורות", "קדשי", "קדשים", "מנין"] ∧
     (words.drop 21).take 4 = ["עור", "העולה", "אשר", "הקריב"]) ∧
    ((covered70 b h ≠ b) ↔ b = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

theorem consequence (b h : Bool) :
    ((words.drop 25).take 6 = ["יכול", "שאני", "מרבה", "אף", "קדשים", "קלים"] ∧
     (words.drop 33).take 8 = ["מה", "עולה", "קדשי", "קדשים", "אף", "כל", "קדשי", "קדשים"]) ∧
    ((b = true → h = true) → covered70 b h = h) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

end Talmud.HidesAndTheClassOfTheBurntOffering
