import VerifiedTalmud.Catalog
/-! 51a:6. Record only the relation stated as fact in Rav Pappa’s remark. Rav Pappa states it as a counterfactual about Rabbi Yose, inferred from his son. The record therefore has an entry only for the son. -/
namespace Talmud.SeatedBeforeRabbi
open Catalog

def words : List String := ["אמר", "רב", "פפא", "בא", "וראה", "כמה", "מחבבין", "זה", "את", "זה", "שאילו", "ר'", "יוסי", "קיים", "היה", "כפוף", "ויושב", "לפני", "רבי", "דהא", "רבי", "ישמעאל", "ברבי", "יוסי", "דממלא", "מקום", "אבותיו", "הוה", "וכפוף", "ויושב", "לפני", "רבי", "וקאמר", "כבר", "הורה", "זקן"]

abbrev satBefore (p : Person) : Option Person := if p = «rabbi-yishmael-b-yose» then some «rabi» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 21).take 3 = ["ישמעאל", "ברבי", "יוסי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 2 = ["יוסי", "קיים"]) else
  if p = «rabi» then decide ((words.drop 17).take 2 = ["לפני", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 20).take 12 = ["רבי", "ישמעאל", "ברבי", "יוסי", "דממלא", "מקום", "אבותיו", "הוה", "וכפוף", "ויושב", "לפני", "רבי"]) ∧
    (satBefore «rabbi-yishmael-b-yose» = some «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 9 = ["שאילו", "ר'", "יוסי", "קיים", "היה", "כפוף", "ויושב", "לפני", "רבי"]) ∧
    (satBefore «rabbi-yose-b-chalafta» = none ∧ satBefore «rabbi-yishmael-b-yose» ≠ none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeatedBeforeRabbi
