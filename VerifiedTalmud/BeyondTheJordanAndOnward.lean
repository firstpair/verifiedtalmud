import VerifiedTalmud.Catalog
/-! 33b:3–4. Only those with none of his three marks: the word ko, the word kakha, or answering and saying. Beyond the Jordan and onward, that is, across it and far from it. -/
namespace Talmud.BeyondTheJordanAndOnward
open Catalog

def paragraph3 : List String := ["תניא", "נמי", "הכי", "רבי", "יהודה", "אומר", "כל", "מקום", "שנאמר", "כה", "ככה", "ענייה", "ואמירה", "אינו", "אלא", "לשון", "הקודש", "כה", "(במדבר", "ו,", "כג)", "כה", "תברכו", "(דברים", "כה,", "ט)", "ככה", "דחליצה", "ענייה", "ואמירה", "דלוים"]
def paragraph4 : List String := ["ברכות", "וקללות", "כיצד", "כיון", "שעברו", "ישראל", "את", "הירדן", "כו'", "תנו", "רבנן", "(דברים", "יא,", "ל)", "הלא", "המה", "בעבר", "הירדן", "מעבר", "לירדן", "ואילך", "דברי", "רבי", "יהודה", "(דברים", "יא,", "ל)", "אחרי", "דרך", "מבוא", "השמש", "מקום", "שחמה", "זורחת"]

def words : List String := paragraph3 ++ paragraph4
abbrev sacredTongueOnly (saysKo saysKakha answerAndSay : Bool) := saysKo || saysKakha || answerAndSay
abbrev farSide (beyondJordan onward : Bool) := beyondJordan && onward

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 5 = ["רבי", "יהודה", "אומר", "כל", "מקום"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 11 = ["כל", "מקום", "שנאמר", "כה", "ככה", "ענייה", "ואמירה", "אינו", "אלא", "לשון", "הקודש"]) ∧
    (sacredTongueOnly a b c = false ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (b o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 6 = ["מעבר", "לירדן", "ואילך", "דברי", "רבי", "יהודה"]) ∧
    (farSide b o = true ↔ b = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases o <;> decide

end Talmud.BeyondTheJordanAndOnward
