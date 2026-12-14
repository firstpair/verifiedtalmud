import VerifiedTalmud.Catalog
/-! 95b:7–9. The first flag marks a festival whose matza is eaten for six further days, the second the first Pesach. Only that festival requires staying overnight; the second Pesach lasts one day and does not. The flags mark whether each of two tannaim reports that Rabbi Yehuda requires staying overnight for the second Pesach. The Gemara answers that the two disagree about his view, so the reports need not agree. -/
namespace Talmud.SecondPesachWithoutLodging
open Catalog

def paragraph7 : List String := ["דוחה", "את", "הטומאה", "כמאן", "כר'", "יהודה"]
def paragraph8 : List String := ["ולרבי", "יהודה", "טעון", "לינה", "והא", "תניא", "ר'", "יהודה", "אומר", "מניין", "לפסח", "שני", "שאין", "טעון", "לינה", "שנאמר", "(דברים", "טז,", "ז)", "ופנית", "בבקר", "והלכת", "לאהליך", "וכתיב", "(דברים", "טז,", "ח)", "ששת", "ימים", "תאכל", "מצות", "הנאכל", "לששה", "טעון", "לינה", "שאין", "נאכל", "לששה", "אין", "טעון", "לינה"]
def paragraph9 : List String := ["תרי", "תנאי", "ואליבא", "דרבי", "יהודה:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev needsLodging (eatenForSix firstPesach : Bool) := eatenForSix && firstPesach
abbrev traditionsAgree (firstRequires secondRequires : Bool) := firstRequires == secondRequires

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["ולרבי", "יהודה"]) else
  false

theorem textualCase (f e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 37).take 10 = ["הנאכל", "לששה", "טעון", "לינה", "שאין", "נאכל", "לששה", "אין", "טעון", "לינה"]) ∧
    (needsLodging true true = true ∧ needsLodging false f = false ∧ needsLodging e false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 3 = ["תרי", "תנאי", "ואליבא"]) ∧
    (traditionsAgree true false = false ∧ traditionsAgree b b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SecondPesachWithoutLodging
