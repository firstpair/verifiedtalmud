import VerifiedTalmud.Catalog
/-! 114b:1–2. The flags mark that mitzvot need intent and that the dipping is to make the children ask. Reish Lakish: mitzvot need intent, so lettuce eaten earlier must be dipped again. Same flags. Even if mitzvot need no intent, a second dipping is needed for the children to notice. -/
namespace Talmud.SecondDippingAndIntent
open Catalog

def paragraph1 : List String := ["אמר", "ר\"ל", "זאת", "אומרת", "מצות", "צריכות", "כוונה", "כיון", "דלא", "בעידן", "חיובא", "דמרור", "הוא", "דאכיל", "ליה", "בבורא", "פה\"א", "הוא", "דאכיל", "ליה", "ודילמא", "לא", "איכוון", "למרור", "הלכך", "בעי", "למהדר", "לאטבולי", "לשם", "מרור", "דאי", "סלקא", "דעתך", "מצוה", "לא", "בעיא", "כוונה", "למה", "לך", "תרי", "טיבולי", "והא", "טביל", "ליה", "חדא", "זימנא"]
def paragraph2 : List String := ["ממאי", "דילמא", "לעולם", "מצות", "אין", "צריכות", "כוונה", "ודקאמרת", "תרי", "טיבולי", "למה", "לי", "כי", "היכי", "דליהוי", "היכירא", "לתינוקות"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsSecondDip (intentRequired forChildren : Bool) : Bool := intentRequired || forChildren

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 5 = ["זאת", "אומרת", "מצות", "צריכות", "כוונה"]) ∧
    (needsSecondDip true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 58).take 5 = ["כי", "היכי", "דליהוי", "היכירא", "לתינוקות"]) ∧
    (needsSecondDip false true = true ∧ needsSecondDip false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondDippingAndIntent
