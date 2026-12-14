import VerifiedTalmud.Catalog
/-! 134b:8–11. Apply the proposed distinction between retrospective and prospective effect in the order of the reports. Keep the temporal scope fixed and compare the two answers attributed to Rabbi Yoḥanan. -/
namespace Talmud.YohananDivorceReports
open Catalog

def paragraph8 : List String := ["כי", "אתא", "רב", "יצחק", "בר", "יוסף", "אמר", "רבי", "יוחנן", "בעל", "שאמר", "גרשתי", "את", "אשתי", "אינו", "נאמן", "מנפח", "רב", "ששת", "בידיה", "אזל", "ליה", "הואיל", "דרב", "יוסף"]
def paragraph9 : List String := ["איני", "והא", "א\"ר", "חייא", "בר", "אבין", "אמר", "רבי", "יוחנן", "בעל", "שאמר", "גרשתי", "את", "אשתי", "נאמן"]
def paragraph10 : List String := ["לא", "קשיא", "כאן", "למפרע"]
def paragraph11 : List String := ["כאן", "להבא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev credited (past : Bool) := !past

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 3).take 1 = ["יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rav-sheshet» then decide ((words.drop 18).take 1 = ["ששת"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 1 = ["יוסף"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 28).take 1 = ["חייא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 42).take 2 = ["כאן", "למפרע"] ∧
     (words.drop 44).take 2 = ["כאן", "להבא"]) ∧
    ((credited a = false ∧ credited b = true) ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 9).take 7 = ["בעל", "שאמר", "גרשתי", "את", "אשתי", "אינו", "נאמן"]) ∧
    (¬ (credited p = false ∧ credited p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.YohananDivorceReports
