import VerifiedTalmud.Catalog
/-! 73b:5. The flag follows only the order in which he mentions them. Which teaching belongs to which tanna is not decided here. Rav Sheizvi’s objection is resolved by separating the sources. -/
namespace Talmud.GalileanOrAkivaSource
open Catalog

def words : List String := ["מתיב", "רב", "שיזבי", "אלו", "מנחות", "נקמצות", "ושיריהן", "לכהנים", "מנחת", "עובדי", "כוכבים", "א\"ר", "יוחנן", "לא", "קשיא", "הא", "רבי", "יוסי", "הגלילי", "הא", "רבי", "עקיבא"]

abbrev named (first : Bool) : Person := if first then «rabbi-yose-hagelili» else «rabbi-akiva»

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 2).take 1 = ["שיזבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 17).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 21).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 9 = ["לא", "קשיא", "הא", "רבי", "יוסי", "הגלילי", "הא", "רבי", "עקיבא"]) ∧
    (named true ≠ named false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 8 = ["מתיב", "רב", "שיזבי", "אלו", "מנחות", "נקמצות", "ושיריהן", "לכהנים"]) ∧
    (named true = «rabbi-yose-hagelili» ∧ named false = «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GalileanOrAkivaSource
