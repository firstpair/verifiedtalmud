import VerifiedTalmud.Catalog
/-! 98b:1–3. The first flag selects Rabbi Shimon ben Yoḥai’s view; the second says the foreleg is whole; the third that it is cooked with the ram. The first view reads “cooked” as requiring a whole foreleg. Rabbi Shimon ben Yoḥai reads “cooked” as cooked together with the ram; the Gemara then discusses whether the foreleg is cut before or after. -/
namespace Talmud.ForelegCookedWithTheRam
open Catalog

def paragraph1 : List String := ["אין", "בשלה", "אלא", "שלימה", "ר'", "שמעון", "בן", "יוחאי", "אומר", "אין", "בשלה", "אלא", "שנתבשלה", "עם", "האיל"]
def paragraph2 : List String := ["דכולי", "עלמא", "בהדי", "איל", "מבשל", "לה", "מר", "סבר", "מחתך", "לה", "והדר", "מבשל", "לה", "ומר", "סבר", "מבשל", "לה", "והדר", "מחתך", "לה"]
def paragraph3 : List String := ["ואי", "בעית", "אימא", "דכ\"ע", "מחתך", "לה", "והדר", "מבשל", "לה", "מיהו", "מר", "סבר", "בהדי", "איל", "מבשל", "לה", "ומר", "סבר", "בקדרה", "אחרת", "מבשל", "לה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev forelegQualifies (shimonView whole cookedWithRam : Bool) : Bool := if shimonView then cookedWithRam else whole

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 5 = ["ר'", "שמעון", "בן", "יוחאי", "אומר"]) else
  false

theorem textualCase (w c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["אין", "בשלה", "אלא", "שלימה"]) ∧
    (forelegQualifies false w c = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

theorem consequence (w c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 6 = ["אין", "בשלה", "אלא", "שנתבשלה", "עם", "האיל"]) ∧
    (forelegQualifies true w c = c) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.ForelegCookedWithTheRam
