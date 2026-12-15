import VerifiedTalmud.Catalog
/-! 22b:17. Assume only the back is exposed to impure liquid. Apply the unified treatment Rav Beivai reports for both classes. Compare that reading with the mishna’s separation of parts for teruma, as Rav Nahman asks. -/
namespace Talmud.WhatCountsAsProvincialSacredFood
open Catalog

def words : List String := ["תני", "רב", "ביבי", "קמיה", "דר\"נ", "כל", "הכלים", "אין", "להם", "אחורים", "ותוך", "אחד", "קדשי", "המקדש", "ואחד", "קדשי", "הגבול", "א\"ל", "קדשי", "הגבול", "מאי", "נינהו", "תרומה", "והתנן", "אחורים", "ותוך", "ובית", "הצביטה", "לתרומה"]

abbrev insideAffected (partsSeparate outsideImpure : Bool) := outsideImpure && !partsSeparate

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 1).take 2 = ["רב", "ביבי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 1 = ["דר\"נ"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 12 = ["כל", "הכלים", "אין", "להם", "אחורים", "ותוך", "אחד", "קדשי", "המקדש", "ואחד", "קדשי", "הגבול"]) ∧
    (insideAffected false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 11 = ["קדשי", "הגבול", "מאי", "נינהו", "תרומה", "והתנן", "אחורים", "ותוך", "ובית", "הצביטה", "לתרומה"]) ∧
    (insideAffected false b ≠ insideAffected true b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WhatCountsAsProvincialSacredFood
