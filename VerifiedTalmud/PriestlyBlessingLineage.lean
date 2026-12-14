import VerifiedTalmud.Catalog
/-! 24b:13. Each flag records whether that sage holds that one is elevated from the priestly blessing to lineage. The wording gives one answer to each without saying which. Both assignments satisfy the wording. Rava refers the question to their dispute. -/
namespace Talmud.PriestlyBlessingLineage
open Catalog

def words : List String := ["רב", "חסדא", "ורבי", "אבינא", "חד", "אמר", "מעלין", "וחד", "אמר", "אין", "מעלין", "א\"ל", "רב", "נחמן", "בר", "יצחק", "לרבא", "מהו", "להעלות", "מנשיאות", "כפים", "ליוחסין", "א\"ל", "פלוגתא", "דרב", "חסדא", "ורבי", "אבינא"]

abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 1 = ["חסדא"]) else
  if p = «rabbi-avina» then decide ((words.drop 3).take 1 = ["אבינא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 13).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rava» then decide ((words.drop 16).take 1 = ["לרבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-avina» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 7 = ["חד", "אמר", "מעלין", "וחד", "אמר", "אין", "מעלין"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-avina» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 5 = ["פלוגתא", "דרב", "חסדא", "ורבי", "אבינא"]) ∧
    (fits a b = fits b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PriestlyBlessingLineage
