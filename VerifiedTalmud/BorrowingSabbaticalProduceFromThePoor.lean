import VerifiedTalmud.Catalog
/-! 62b:8. They borrowed Sabbatical-Year produce from the poor and repaid them in the eighth year; the flags mark borrowing in the seventh and repaying in the eighth year. Rabbi Yoḥanan said they acted properly; anyone the model marks as approving is he. The school is that of Rabbi Yannai. -/
namespace Talmud.BorrowingSabbaticalProduceFromThePoor
open Catalog

def words : List String := ["דבי", "רבי", "ינאי", "יזפי", "פירי", "שביעית", "מעניים", "ופרעו", "להו", "בשמינית", "אתו", "אמרו", "ליה", "לרבי", "יוחנן", "אמר", "להו", "יאות", "הן", "עבדין"]

abbrev approved (borrowedSeventh repaidEighth : Bool) : Bool := borrowedSeventh && repaidEighth
abbrev approves (p : Person) : Bool := decide (p = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 2 = ["רבי", "ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["יזפי", "פירי", "שביעית", "מעניים", "ופרעו", "להו", "בשמינית"]) ∧
    (approved true true = true ∧ approved b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["אמר", "להו", "יאות", "הן", "עבדין"]) ∧
    (∀ p : Person, approves p = true → p = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.BorrowingSabbaticalProduceFromThePoor
