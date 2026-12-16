import VerifiedTalmud.Catalog
/-! 3b:1. Elijah’s words to Ahab are distinguished from the continued presence of ordinary dew. Record only whether rain and some dew are observable. Keep rainfall fixed. Restoring the dew of blessing leaves the observed pair unchanged exactly when ordinary dew is present. -/
namespace Talmud.OrdinaryDewAndDewOfBlessing
open Catalog

def words : List String := ["דלא", "מיעצר", "וכי", "מאחר", "דלא", "מיעצר", "אליהו", "אשתבועי", "למה", "ליה", "הכי", "קא\"ל", "אפילו", "טל", "דברכה", "נמי", "לא", "אתי", "וליהדריה", "לטל", "דברכה", "משום", "דלא", "מינכרא", "מילתא"]

abbrev observed922 (rain ordinary blessed : Bool) := (rain, ordinary || blessed)

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 6).take 1 = ["אליהו"]) else
  false

theorem textualCase (special : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 6).take 4 = ["אליהו", "אשתבועי", "למה", "ליה"] ∧
     (words.drop 12).take 6 = ["אפילו", "טל", "דברכה", "נמי", "לא", "אתי"]) ∧
    (observed922 false true special = (false,true)) := by
  refine ⟨by decide, ?_⟩
  cases special <;> decide

theorem consequence (rain ordinary : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 18).take 7 = ["וליהדריה", "לטל", "דברכה", "משום", "דלא", "מינכרא", "מילתא"]) ∧
    (observed922 rain ordinary false = observed922 rain ordinary true ↔ ordinary = true) := by
  refine ⟨by decide, ?_⟩
  cases rain <;> cases ordinary <;> decide

end Talmud.OrdinaryDewAndDewOfBlessing
