import VerifiedTalmud.Catalog
/-! 78a:14. Track the views Rabbi Yose mentions, leaving the conditions of his agreement open. The same two authorities occur for both types of offering. The offering type alone cannot resolve Rav Pappa’s question. -/
namespace Talmud.PappaDoubleEndorsement
open Catalog

def words : List String := ["א\"ל", "רב", "פפא", "לאביי", "ורבי", "יוסי", "שטרא", "מזכי", "לבי", "תרי", "הוא", "דתניא", "א\"ר", "יוסי", "רואה", "אני", "את", "דברי", "רבי", "אליעזר", "בזבחים", "ודברי", "רבי", "יהושע", "בזבחים", "ודברי", "רבי", "אליעזר", "במנחות", "ודברי", "רבי", "יהושע", "במנחות"]

def citedView (p : Person) (meal : Bool) : Prop := if meal then p ∈ [«rabbi-eliezer-b-hyrcanus», «rabbi-yehoshua-b-hananyah»] else p ∈ [«rabbi-eliezer-b-hyrcanus», «rabbi-yehoshua-b-hananyah»]

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «abaye» then decide ((words.drop 3).take 1 = ["לאביי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 1 = ["יוסי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 23).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 3 = ["רב", "פפא", "לאביי"] ∧
     (words.drop 17).take 8 = ["דברי", "רבי", "אליעזר", "בזבחים", "ודברי", "רבי", "יהושע", "בזבחים"]) ∧
    (citedView «rabbi-eliezer-b-hyrcanus» false ∧ citedView «rabbi-yehoshua-b-hananyah» false ∧ «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  unfold citedView
  decide

theorem consequence (p : Person) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 8 = ["ודברי", "רבי", "אליעזר", "במנחות", "ודברי", "רבי", "יהושע", "במנחות"]) ∧
    (citedView p false ↔ citedView p true) := by
  refine ⟨by decide, ?_⟩
  simp [citedView]

end Talmud.PappaDoubleEndorsement
