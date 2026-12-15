import VerifiedTalmud.Catalog
/-! 72a:10–11. The staves loosen but do not slip out. The first flag says they loosen, the second that they slip out. That the staves do not move at all. The first flag says they are fixed, the second that they can be taken out; the second verse rules out the first reading, as the model of both verses shows. -/
namespace Talmud.StavesLoosenButDoNotSlip
open Catalog

def paragraph10 : List String := ["רבי", "יוסי", "בר'", "חנינא", "רמי", "כתיב", "(שמות", "כה,", "טו)", "בטבעות", "הארון", "יהיו", "הבדים", "לא", "יסורו", "ממנו", "וכתיב", "(שמות", "כז,", "ז)", "והובא", "את", "בדיו", "בטבעות", "הא", "כיצד", "מתפרקין", "ואין", "נשמטין"]
def paragraph11 : List String := ["תניא", "נמי", "הכי", "בטבעות", "הארון", "יהיו", "הבדים", "יכול", "לא", "יהיו", "זזין", "ממקומן", "ת\"ל", "והובא", "את", "בדיו", "בטבעות", "אי", "והובא", "את", "בדיו", "יכול", "יהיו", "נכנסין", "ויוצאין", "ת\"ל", "בטבעות", "הארון", "יהיו", "הבדים", "הא", "כיצד", "מתפרקין", "ואין", "נשמטין"]

def words : List String := paragraph10 ++ paragraph11
abbrev bothVerses (loosens slipsOut : Bool) : Bool := loosens && !slipsOut
abbrev firstVerseAlone (fixed : Bool) (removable : Bool) : Bool := fixed && !removable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 24).take 5 = ["הא", "כיצד", "מתפרקין", "ואין", "נשמטין"]) ∧
    (bothVerses true false = true ∧ bothVerses l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 36).take 5 = ["יכול", "לא", "יהיו", "זזין", "ממקומן"]) ∧
    (firstVerseAlone true false = true ∧ firstVerseAlone f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.StavesLoosenButDoNotSlip
