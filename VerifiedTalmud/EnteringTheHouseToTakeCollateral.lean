import VerifiedTalmud.Catalog
/-! 113b:3–4. The first flag marks a court agent (otherwise the creditor), the second the ruling of the other baraita. In the first baraita even the court agent may not enter but stands outside. The flags are as before. In the other baraita the creditor stands outside, but the court agent may enter and take collateral. -/
namespace Talmud.EnteringTheHouseToTakeCollateral
open Catalog

def paragraph3 : List String := ["תנאי", "היא", "דתניא", "שליח", "ב\"ד", "שבא", "למשכנו", "לא", "יכנס", "לביתו", "למשכנו", "אלא", "עומד", "מבחוץ", "והלה", "מוציא", "לו", "משכון", "שנאמר", "(דברים", "כד,", "יא)", "בחוץ", "תעמוד", "והאיש"]
def paragraph4 : List String := ["ותניא", "אידך", "בע\"ח", "שבא", "למשכנו", "לא", "יכנס", "לביתו", "למשכנו", "אלא", "עומד", "בחוץ", "והלה", "נכנס", "ומוציא", "לו", "משכונו", "שנאמר", "בחוץ", "תעמוד", "ושליח", "ב\"ד", "שבא", "למשכנו", "הרי", "זה", "נכנס", "לביתו", "וממשכנו"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayEnter (courtAgent secondBaraita : Bool) : Bool := courtAgent && secondBaraita

theorem textualCase (a : Bool) :
    ((words.drop 3).take 7 = ["שליח", "ב\"ד", "שבא", "למשכנו", "לא", "יכנס", "לביתו"]) ∧
    (mayEnter a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    ((words.drop 45).take 9 = ["ושליח", "ב\"ד", "שבא", "למשכנו", "הרי", "זה", "נכנס", "לביתו", "וממשכנו"]) ∧
    (mayEnter false s = false ∧ mayEnter true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EnteringTheHouseToTakeCollateral
