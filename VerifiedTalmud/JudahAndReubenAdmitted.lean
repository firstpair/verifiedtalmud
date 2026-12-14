import VerifiedTalmud.Catalog
/-! 7b:7–9. The first flag marks admission, the second shame that would have held it back. The verse records Judah’s admission concerning Tamar; for Reuben the Gemara cites Rabbi Shmuel bar Naḥmani in Rabbi Yoḥanan’s name on “Let Reuben live.” -/
namespace Talmud.JudahAndReubenAdmitted
open Catalog

def paragraph7 : List String := ["יהודה", "הודה", "ולא", "בוש", "מה", "היה", "סופו", "נחל", "חיי", "העולם", "הבא", "ראובן", "הודה", "ולא", "בוש", "מה", "היה", "סופו", "נחל", "חיי", "העולם", "הבא", "ומה", "שכרן", "מה", "שכרן", "כדקא", "אמרינן", "אלא", "מה", "שכרן", "בעולם", "הזה", "(איוב", "טו,", "יט)", "להם", "לבדם", "נתנה", "הארץ", "ולא", "עבר", "זר", "בתוכם"]
def paragraph8 : List String := ["בשלמא", "ביהודה", "אשכחן", "דאודי", "דכתיב", "(בראשית", "לח,", "כו)", "ויכר", "יהודה", "ויאמר", "צדקה", "ממני", "אלא", "ראובן", "מנלן", "דאודי"]
def paragraph9 : List String := ["דא\"ר", "שמואל", "בר", "נחמני", "אמר", "ר'", "יוחנן", "מאי", "דכתיב", "(דברים", "לג,", "ו)", "יחי", "ראובן", "ואל", "ימות", "(דברים", "לג,", "ז)", "וזאת", "ליהודה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev inheritsWorldToCome (admitted ashamed : Bool) := admitted && !ashamed

def inPassage (p : Person) : Bool :=
  if p = «judah» then decide ((words.drop 0).take 1 = ["יהודה"]) else
  if p = «reuben» then decide ((words.drop 11).take 1 = ["ראובן"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 62).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 66).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «judah» = true ∧
     inPassage «reuben» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 11 = ["יהודה", "הודה", "ולא", "בוש", "מה", "היה", "סופו", "נחל", "חיי", "העולם", "הבא"]) ∧
    (inheritsWorldToCome true false = true ∧ inheritsWorldToCome false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «judah» = true ∧
     inPassage «reuben» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 52).take 5 = ["ויכר", "יהודה", "ויאמר", "צדקה", "ממני"]) ∧
    (inheritsWorldToCome true false = true ∧ inheritsWorldToCome true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudahAndReubenAdmitted
