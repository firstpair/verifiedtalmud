import VerifiedTalmud.Catalog
/-! 47a:13–14. A maneh is one hundred dinars. Use the same maneh of one hundred dinars. -/
namespace Talmud.ManehMinusDenar
open Catalog

def paragraph13 : List String := ["ואלא", "הא", "דאמר", "רבי", "אלעזר", "התקדשי", "לי", "במנה", "ונתן", "לה", "דינר", "הרי", "זו", "מקודשת", "וישלים", "לימא", "כתנאי", "אמרה", "לשמעתיה", "אמרי", "מנה", "חסר", "דינר", "כסיפא", "לה", "מילתא", "למיתבעיה", "מנה", "חסר", "תשעים", "ותשע", "לא", "כסיפא", "לה", "מילתא", "למיתבעיה"]
def paragraph14 : List String := ["מיתיבי", "האומר", "לאשה", "התקדשי", "לי", "בפקדון", "שיש", "לי", "בידך", "והלכה", "ומצאתו", "שנגנב", "או", "שאבד", "אם", "נשתייר", "הימנו", "שוה", "פרוטה", "מקודשת", "ואם", "לאו", "אינה", "מקודשת", "ובמלוה", "אף", "על", "פי", "שלא", "נשתייר", "הימנו", "שוה", "פרוטה", "מקודשת", "רבי", "שמעון", "בן", "אלעזר", "אומר", "משום", "רבי", "מאיר", "מלוה"]

def words : List String := paragraph13 ++ paragraph14


def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 1 = ["אלעזר"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 71).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-meir» then decide ((words.drop 77).take 1 = ["מאיר"]) else
  false

theorem textualCase (maneh given : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 7 = ["מנה", "חסר", "דינר", "כסיפא", "לה", "מילתא", "למיתבעיה"]) ∧
    (maneh = 100 → given = 1 → maneh - given = 99) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (maneh owed : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 27).take 9 = ["מנה", "חסר", "תשעים", "ותשע", "לא", "כסיפא", "לה", "מילתא", "למיתבעיה"]) ∧
    (maneh = 100 → owed = 99 → maneh - owed = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ManehMinusDenar
