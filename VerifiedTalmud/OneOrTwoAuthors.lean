import VerifiedTalmud.Catalog
/-! 9b:14. A true flag means the two clauses are split between authorities. Rav Ḥisda accepts the split. Rav Yosef assigns the whole Mishnah to Rabbi, who follows different tannaim in each clause. The count concerns the redactor only. -/
namespace Talmud.OneOrTwoAuthors
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "אין", "רישא", "רבנן", "וסיפא", "ר\"מ", "רב", "יוסף", "אמר", "רבי", "היא", "ונסיב", "לה", "אליבא", "דתנאי:"]

abbrev authors (split : Bool) : Nat := if split then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 1 = ["יוסף"]) else
  if p = «rabi» then decide ((words.drop 11).take 2 = ["רבי", "היא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 3).take 3 = ["אין", "רישא", "רבנן"]) ∧
    (authors s = 2 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 6 = ["רבי", "היא", "ונסיב", "לה", "אליבא", "דתנאי:"]) ∧
    (authors a = authors b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OneOrTwoAuthors
