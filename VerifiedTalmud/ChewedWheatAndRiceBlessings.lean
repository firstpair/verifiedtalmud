import VerifiedTalmud.Catalog
/-! 37a:11–12. Code “who creates fruit of the ground” as one and “who creates kinds of seeds” as two; the first flag marks Rabbi Yehuda’s view. The Rabbis say the first blessing, Rabbi Yehuda the more specific one. Code fruit of the ground as one, kinds of nourishment as two, the one blessing abridged from three as three. The flags mark rice that was ground and cooked, and the blessing at the end. -/
namespace Talmud.ChewedWheatAndRiceBlessings
open Catalog

def paragraph11 : List String := ["אמר", "מר", "הכוסס", "את", "החטה", "מברך", "עליה", "בורא", "פרי", "האדמה", "והתניא", "בורא", "מיני", "זרעים", "לא", "קשיא", "הא", "ר'", "יהודה", "והא", "רבנן", "דתנן", "ועל", "ירקות", "אומר", "בורא", "פרי", "האדמה", "ר'", "יהודה", "אומר", "בורא", "מיני", "דשאים:"]
def paragraph12 : List String := ["אמר", "מר", "הכוסס", "את", "האורז", "מברך", "עליו", "בורא", "פרי", "האדמה", "טחנו", "אפאו", "ובשלו", "אע\"פ", "שהפרוסות", "קיימות", "בתחלה", "מברך", "עליו", "בורא", "מיני", "מזונות", "ולבסוף", "ברכה", "אחת", "מעין", "שלש"]

def words : List String := paragraph11 ++ paragraph12
abbrev blessing (yehuda chewedRaw : Bool) : Nat := if !chewedRaw then 0 else if yehuda then 2 else 1
abbrev riceBlessings (cooked atEnd : Bool) : Nat := if !cooked then 1 else if atEnd then 3 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 4 = ["ר'", "יהודה", "אומר", "בורא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 5 = ["הא", "ר'", "יהודה", "והא", "רבנן"]) ∧
    (blessing y true ≠ 0 ∧ blessing true true = 2 ∧ blessing false true = 1) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 56).take 5 = ["ולבסוף", "ברכה", "אחת", "מעין", "שלש"]) ∧
    (riceBlessings false e = 1 ∧ riceBlessings true false = 2 ∧ riceBlessings true true = 3) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ChewedWheatAndRiceBlessings
