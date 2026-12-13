import VerifiedTalmud.Catalog
/-! 50b:12. Model the stated objection as a conflict between a public demonstration of permission and an existing custom of restriction. The public setting matters only when both substantive premises hold. Even granting permission, the objection as modeled fails whenever there is no restrictive practice or no public demonstration. This does not decide the later response. -/
namespace Talmud.YosefAndAbayeOnTheRiceCustom
open Catalog

def words : List String := ["בני", "חוזאי", "נהגי", "דמפרשי", "חלה", "מארוזא", "אתו", "ואמרו", "ליה", "לרב", "יוסף", "אמר", "להו", "ניכלה", "זר", "באפייהו", "איתיביה", "אביי", "דברים", "המותרים", "ואחרים", "נהגו", "בהן", "איסור"]

def conflict (permitted custom publicAct : Bool) := permitted && custom && publicAct

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 2 = ["לרב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 3 = ["דמפרשי", "חלה", "מארוזא"] ∧
     (words.drop 13).take 3 = ["ניכלה", "זר", "באפייהו"] ∧
     (words.drop 18).take 6 = ["דברים", "המותרים", "ואחרים", "נהגו", "בהן", "איסור"]) ∧
    (conflict p c true ≠ conflict p c false ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (c a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 2 = ["איתיביה", "אביי"] ∧
     (words.drop 18).take 2 = ["דברים", "המותרים"] ∧
     (words.drop 21).take 3 = ["נהגו", "בהן", "איסור"]) ∧
    (conflict true c a = false ↔ c = false ∨ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.YosefAndAbayeOnTheRiceCustom
