import VerifiedTalmud.Catalog
/-! 11b:5–6. Count regnal years from one. Rava explains the king’s settled mind by a calculation he thought free of his predecessor’s error. The figures of the calculation lie outside these paragraphs. -/
namespace Talmud.ThirdYearSettledMind
open Catalog

def paragraph5 : List String := ["והא", "איכא", "כורש", "דכתיב", "(עזרא", "א,", "ב)", "כה", "אמר", "כורש", "מלך", "פרס", "כל", "ממלכות", "הארץ", "נתן", "לי", "ה'", "התם", "אשתבוחי", "הוא", "דקא", "משתבח", "בנפשיה:"]
def paragraph6 : List String := ["(אסתר", "א,", "ב)", "בימים", "ההם", "כשבת", "המלך", "וכתיב", "בתריה", "בשנת", "שלש", "למלכו", "אמר", "רבא", "מאי", "כשבת", "לאחר", "שנתיישבה", "דעתו", "אמר", "בלשצר", "חשב", "וטעה", "אנא", "חשיבנא", "ולא", "טעינא"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 37).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 33).take 3 = ["בשנת", "שלש", "למלכו"]) ∧
    (a = 3 → a - 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b t : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 44).take 7 = ["בלשצר", "חשב", "וטעה", "אנא", "חשיבנא", "ולא", "טעינא"]) ∧
    (b < t → b ≠ t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirdYearSettledMind
