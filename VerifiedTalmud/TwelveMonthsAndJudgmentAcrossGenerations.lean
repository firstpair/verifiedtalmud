import VerifiedTalmud.Catalog
/-! 17a:3–4. Use the first two labels only for the bodily offenses in the opening clause. Malachi is its scriptural citation. Represent the example of leading others into sin by multitudes. None means the text gives no finite month count for that case. -/
namespace Talmud.TwelveMonthsAndJudgmentAcrossGenerations
open Catalog

def paragraph3 : List String := ["פושעי", "ישראל", "בגופן", "ופושעי", "אומות", "העולם", "בגופן", "יורדין", "לגיהנם", "ונידונין", "בה", "י\"ב", "חדש", "לאחר", "י\"ב", "חדש", "גופן", "כלה", "ונשמתן", "נשרפת", "ורוח", "מפזרתן", "תחת", "כפות", "רגלי", "צדיקים", "שנא'", "(מלאכי", "ג,", "כא)", "ועסותם", "רשעים", "כי", "יהיו", "אפר", "תחת", "כפות", "רגליכם"]
def paragraph4 : List String := ["אבל", "המינין", "והמסורות", "והאפיקורסים", "שכפרו", "בתורה", "ושכפרו", "בתחיית", "המתים", "ושפירשו", "מדרכי", "צבור", "ושנתנו", "חיתיתם", "בארץ", "חיים", "ושחטאו", "והחטיאו", "את", "הרבים", "כגון", "ירבעם", "בן", "נבט", "וחביריו", "יורדין", "לגיהנם", "ונידונין", "בה", "לדורי", "דורות", "שנאמר", "(ישעיהו", "סו,", "כד)", "ויצאו", "וראו", "בפגרי", "האנשים", "הפושעים", "בי", "וגו'"]

def words : List String := paragraph3 ++ paragraph4
abbrev citations := [«malachi»,«isaiah»]
abbrev examplePerson := «yerovam-(son-of-nebat)»
inductive Group where | israel | nations | multitudes deriving DecidableEq
abbrev months (g : Group) : Option Nat := if g == .multitudes then none else some 12

def inPassage (p : Person) : Bool :=
  if p = «malachi» then decide ((words.drop 27).take 1 = ["(מלאכי"]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 59).take 3 = ["ירבעם", "בן", "נבט"]) else
  if p = «isaiah» then decide ((words.drop 70).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «malachi» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 0).take 7 = ["פושעי", "ישראל", "בגופן", "ופושעי", "אומות", "העולם", "בגופן"] ∧
     (words.drop 9).take 4 = ["ונידונין", "בה", "י\"ב", "חדש"] ∧
     (words.drop 27).take 3 = ["(מלאכי", "ג,", "כא)"]) ∧
    (citations.head? = some «malachi» ∧ months .israel = some 12 ∧ months .nations = months .israel) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Group) :
    (inPassage «malachi» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 54).take 9 = ["ושחטאו", "והחטיאו", "את", "הרבים", "כגון", "ירבעם", "בן", "נבט", "וחביריו"] ∧
     (words.drop 65).take 4 = ["ונידונין", "בה", "לדורי", "דורות"] ∧
     (words.drop 70).take 3 = ["(ישעיהו", "סו,", "כד)"]) ∧
    (examplePerson = «yerovam-(son-of-nebat)» ∧ citations.getLast? = some «isaiah» ∧ (months g = none ↔ g = .multitudes)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TwelveMonthsAndJudgmentAcrossGenerations
