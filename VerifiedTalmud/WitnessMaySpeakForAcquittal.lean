import VerifiedTalmud.Catalog
/-! 33b:14–16. In a capital case a witness may argue for acquittal but not for conviction. Flags: for acquittal; a capital case. “All” means one of the students, not the witnesses, so the mishna holds for everyone. -/
namespace Talmud.WitnessMaySpeakForAcquittal
open Catalog

def paragraph14 : List String := ["דיני", "ממונות", "הכל", "כו':", "הכל", "ואפילו", "עדים", "נימא", "מתניתין", "ר'", "יוסי", "ברבי", "יהודה", "היא", "ולא", "רבנן"]
def paragraph15 : List String := ["דתניא", "(במדבר", "לה,", "ל)", "ועד", "אחד", "לא", "יענה", "בנפש", "בין", "לזכות", "בין", "לחובה", "ר'", "יוסי", "בר'", "יהודה", "אומר", "עונה", "לזכות", "ואין", "עונה", "לחובה"]
def paragraph16 : List String := ["אמר", "רב", "פפא", "באחד", "מן", "התלמידים", "ודברי", "הכל"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev witnessMaySpeak (forAcquittal capital : Bool) := forAcquittal || !capital
abbrev includedInAll (student witness : Bool) := student && !witness

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 29).take 4 = ["ר'", "יוסי", "בר'", "יהודה"]) else
  if p = «rav-pappa» then decide ((words.drop 39).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 29).take 10 = ["ר'", "יוסי", "בר'", "יהודה", "אומר", "עונה", "לזכות", "ואין", "עונה", "לחובה"]) ∧
    (witnessMaySpeak a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 39).take 8 = ["אמר", "רב", "פפא", "באחד", "מן", "התלמידים", "ודברי", "הכל"]) ∧
    (includedInAll true false = true ∧ includedInAll s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WitnessMaySpeakForAcquittal
