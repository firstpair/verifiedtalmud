import VerifiedTalmud.Catalog
/-! 58b:7–8. The flags mark a case where the ruling was stated and whether it applies. Mar bar Rav Ashi wished to extend it. The Rav Oshaya who answers him is not identified with a catalog entry. The flags mark the two emerging at one place and merging within a fingerbreadth. Natan bar Sheila, the chief butcher of Tzippori who testified before Rabbi, has no catalog entry. -/
namespace Talmud.TwoIntestinesTestimony
open Catalog

def paragraph7 : List String := ["ההוא", "גובתא", "דהוה", "מעברא", "מבי", "כסי", "לכרסא", "סבר", "מר", "בר", "רב", "אשי", "לאכשורה", "אמר", "ליה", "רב", "אושעיא", "אטו", "כולהו", "בחדא", "מחיתא", "מחתינהו", "היכא", "דאתמר", "אתמר", "היכא", "דלא", "אתמר", "לא", "אתמר"]
def paragraph8 : List String := ["העיד", "נתן", "בר", "שילא", "רב", "טבחיא", "דציפורי", "לפני", "רבי", "על", "שני", "בני", "מעים", "היוצאין", "מן", "הבהמה", "כאחד", "שהיא", "טרפה", "וכנגדן", "בעוף", "כשרה", "במה", "דברים", "אמורים", "שיוצאין", "בשני", "מקומות", "אבל", "יוצאין", "במקום", "אחד", "וכלין", "עד", "כאצבע", "כשרה"]

def words : List String := paragraph7 ++ paragraph8
abbrev fit (onePlace : Bool) (joinWithinFinger : Bool) := onePlace && joinWithinFinger

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 8).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «rabi» then decide ((words.drop 37).take 2 = ["לפני", "רבי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 22).take 8 = ["היכא", "דאתמר", "אתמר", "היכא", "דלא", "אתמר", "לא", "אתמר"]) ∧
    ((s && s) = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 59).take 7 = ["יוצאין", "במקום", "אחד", "וכלין", "עד", "כאצבע", "כשרה"]) ∧
    (fit a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoIntestinesTestimony
