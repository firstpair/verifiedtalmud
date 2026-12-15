import VerifiedTalmud.Catalog
/-! 113b:4–6. By Torah law she can be divorced, like a sane woman divorced against her will. The first flag says divorce against her will is valid, the second that she is insane; her consent is not needed, so insanity does not matter. So that men will not treat her as ownerless; this applies when she can guard neither her bill of divorce nor herself. The school of Rabbi Yannai then challenges the Torah ruling from “and he shall give it into her hand”. -/
namespace Talmud.InsaneWifeAndTheOwnerlessConcern
open Catalog

def paragraph4 : List String := ["נשתטית", "וכו':", "א\"ר", "יצחק", "דבר", "תורה", "שוטה", "מתגרשת", "מידי", "דהוה", "אפקחת", "בעל", "כרחה", "ומה", "טעם", "אמרו", "אינה", "מגורשת", "שלא", "ינהגו", "בה", "מנהג", "הפקר"]
def paragraph5 : List String := ["היכי", "דמי", "אילימא", "דיודעת", "לשמור", "גיטה", "ויודעת", "לשמור", "עצמה", "מי", "נהגי", "בה", "מנהג", "הפקר", "אלא", "דאין", "יודעת", "לשמור", "לא", "גיטה", "ולא", "עצמה"]
def paragraph6 : List String := ["דבר", "תורה", "שוטה", "מתגרשת", "והא", "אמר", "דבי", "רבי", "ינאי", "(דברים", "כד,", "א)", "ונתן", "בידה", "מי", "שיש", "לה", "יד", "לגרש", "עצמה", "יצתה", "זו", "שאין", "לה", "יד", "לגרש", "עצמה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev torahDivorce (againstWillValid insane : Bool) : Bool := againstWillValid || !insane
abbrev treatedOwnerless (guardsGet guardsSelf : Bool) : Bool := !guardsGet && !guardsSelf

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 2 = ["א\"ר", "יצחק"]) else
  if p = «rabbi-yannai» then decide ((words.drop 51).take 3 = ["דבי", "רבי", "ינאי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 4).take 9 = ["דבר", "תורה", "שוטה", "מתגרשת", "מידי", "דהוה", "אפקחת", "בעל", "כרחה"]) ∧
    (torahDivorce true i = true ∧ torahDivorce false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 37).take 8 = ["אלא", "דאין", "יודעת", "לשמור", "לא", "גיטה", "ולא", "עצמה"]) ∧
    (treatedOwnerless false false = true ∧ treatedOwnerless true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.InsaneWifeAndTheOwnerlessConcern
