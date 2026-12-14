import VerifiedTalmud.Catalog
/-! 10b:30–31. A flag marks whether an application is above the red line. Rabbi Elazar son of Rabbi Shimon treats the two zones as distinct. Measure heights on the altar wall with the red line strictly between the two applications. -/
namespace Talmud.BloodAboveAndBelowLine
open Catalog

def paragraph30 : List String := ["ואי", "בעית", "אימא", "הא", "מני", "רבי", "אלעזר", "ברבי", "שמעון", "היא", "דאמר", "האי", "מקום", "לחוד", "והאי", "מקום", "לחוד"]
def paragraph31 : List String := ["דתניא", "דמים", "התחתונים", "ניתנין", "מחוט", "הסיקרא", "ולמטה", "והעליונים", "מחוט", "הסיקרא", "ולמעלה", "אמר", "רבי", "אלעזר", "ברבי", "שמעון", "במה", "דברים", "אמורין", "בעולת", "העוף", "אבל", "בחטאת", "בהמה", "היא", "עצמה", "אין", "נעשה", "אלא", "על", "גופה", "של", "קרן:"]

def words : List String := paragraph30 ++ paragraph31
abbrev samePlace (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 6).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 11).take 6 = ["האי", "מקום", "לחוד", "והאי", "מקום", "לחוד"]) ∧
    (samePlace a b = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (lo line hi : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 18).take 10 = ["דמים", "התחתונים", "ניתנין", "מחוט", "הסיקרא", "ולמטה", "והעליונים", "מחוט", "הסיקרא", "ולמעלה"]) ∧
    (lo < line → line < hi → lo < hi) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BloodAboveAndBelowLine
