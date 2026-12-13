import VerifiedTalmud.Catalog
/-! 113b:12. Treat capacity or prior nursing as establishing the maternal category in the argument Rav draws from Shmuel. The capacity reading adds precisely the case with capacity but no prior nursing. If prior nursing entails capacity, the broader test agrees with capacity alone. In particular the absence of prior nursing does not settle the comparison. -/
namespace Talmud.AFirstOffspringAndTheMaternalCategory
open Catalog

def words : List String := ["בעא", "מיניה", "רב", "אחדבוי", "בר", "אמי", "מרב", "המבשל", "בחלב", "גדי", "שלא", "הניקה", "מהו", "א\"ל", "מדאיצטריכא", "לשמואל", "למימר", "בחלב", "אמו", "ולא", "בחלב", "זכר", "זכר", "הוא", "דלא", "אתי", "לכלל", "אם", "אבל", "האי", "כיון", "דבא", "לכלל", "אם", "אסור"]

def broad (capable already : Bool) := capable || already

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["מרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 1 = ["לשמואל"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 5 = ["בחלב", "אמו", "ולא", "בחלב", "זכר"] ∧
     (words.drop 28).take 7 = ["אבל", "האי", "כיון", "דבא", "לכלל", "אם", "אסור"]) ∧
    (broad c a ≠ a ↔ c = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (c a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 3 = ["גדי", "שלא", "הניקה"] ∧
     (words.drop 22).take 6 = ["זכר", "הוא", "דלא", "אתי", "לכלל", "אם"]) ∧
    ((a = true → c = true) → broad c a = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.AFirstOffspringAndTheMaternalCategory
