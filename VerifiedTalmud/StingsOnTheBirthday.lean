import VerifiedTalmud.Catalog
/-! 50a:9. The flags record a sting on the birthday and a scorpion rather than a hornet. On another day the sting is not fatal. A hornet sting is fatal to a one-year-old on his birthday; a scorpion to a six-year-old. -/
namespace Talmud.StingsOnTheBirthday
open Catalog

def words : List String := ["אמר", "אביי", "אמרה", "לי", "אם", "האי", "בר", "שית", "דטרקא", "ליה", "עקרבא", "ביומא", "דמישלם", "שית", "לא", "חיי", "מאי", "אסותיה", "מררתא", "דדיה", "חיורתא", "בשיכרא", "נשפייה", "ונשקייה", "האי", "בר", "שתא", "דטריק", "ליה", "זיבורא", "ביומא", "דמישלם", "שתא", "לא", "חיי", "מאי", "אסותיה", "אצותא", "דדיקלא", "במיא", "נשפייה", "ונשקייה"]

def fatal (age : Nat) (onBirthday scorpion : Bool) : Bool := onBirthday && ((scorpion && age == 6) || (!scorpion && age == 1))

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "אמרה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 6 = ["דטרקא", "ליה", "עקרבא", "ביומא", "דמישלם", "שית"]) ∧
    (fatal 6 false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 27).take 6 = ["דטריק", "ליה", "זיבורא", "ביומא", "דמישלם", "שתא"]) ∧
    (fatal 1 true false = true ∧ fatal 6 true true = true ∧ fatal 1 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StingsOnTheBirthday
