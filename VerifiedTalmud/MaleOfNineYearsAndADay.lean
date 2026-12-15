import VerifiedTalmud.Catalog
/-! 54b:23. The inputs are full years and extra days. A male of nine years and one day counts; at nine years exactly, not yet. A boy of ten is past the threshold of nine years and a day. -/
namespace Talmud.MaleOfNineYearsAndADay
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "זכר", "בן", "תשע", "שנים", "ויום", "אחד"]

abbrev countsAsMale (years extraDays : Nat) : Bool := decide (9 < years) || (years == 9 && decide (0 < extraDays))

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 3).take 6 = ["זכר", "בן", "תשע", "שנים", "ויום", "אחד"]) ∧
    (countsAsMale 9 1 = true ∧ countsAsMale 9 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["תניא", "כוותיה", "דרב"]) ∧
    (countsAsMale 10 0 = true ∧ countsAsMale 8 30 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaleOfNineYearsAndADay
