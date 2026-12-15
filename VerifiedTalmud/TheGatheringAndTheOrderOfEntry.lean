import VerifiedTalmud.Catalog
/-! 2a:7–8. The transmission offers two names for the homily. Preserve both possibilities without turning them into a chain of teachers. The citation describes gathering. The instruction concerns admission, counting nations per entry rather than persons. -/
namespace Talmud.TheGatheringAndTheOrderOfEntry
open Catalog

def paragraph7 : List String := ["דרש", "ר'", "חנינא", "בר", "פפא", "ואיתימא", "ר'", "שמלאי", "לעתיד", "לבא", "מביא", "הקדוש", "ברוך", "הוא", "ס\"ת", "[ומניחו]", "בחיקו", "ואומר", "למי", "שעסק", "בה", "יבא", "ויטול", "שכרו"]
def paragraph8 : List String := ["מיד", "מתקבצין", "ובאין", "עובדי", "כוכבים", "בערבוביא", "שנאמר", "(ישעיהו", "מג,", "ט)", "כל", "הגוים", "נקבצו", "יחדו", "[וגו']", "אמר", "להם", "הקדוש", "ברוך", "הוא", "אל", "תכנסו", "לפני", "בערבוביא", "אלא", "תכנס", "כל", "אומה", "ואומה"]

def words : List String := paragraph7 ++ paragraph8
abbrev attribution (alternative : Bool) := if alternative then «rabbi-simlai» else «rabbi-hanina-b-pappa»
abbrev enters (groupSize : Nat) := groupSize = 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 1).take 4 = ["ר'", "חנינא", "בר", "פפא"]) else
  if p = «rabbi-simlai» then decide ((words.drop 6).take 2 = ["ר'", "שמלאי"]) else
  if p = «isaiah» then decide ((words.drop 31).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 0).take 8 = ["דרש", "ר'", "חנינא", "בר", "פפא", "ואיתימא", "ר'", "שמלאי"]) ∧
    (attribution a ≠ attribution (!a) ∧ attribution a ≠ «isaiah») := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 34).take 4 = ["כל", "הגוים", "נקבצו", "יחדו"] ∧
     (words.drop 44).take 9 = ["אל", "תכנסו", "לפני", "בערבוביא", "אלא", "תכנס", "כל", "אומה", "ואומה"]) ∧
    (enters 1 ∧ ¬ enters (n+2)) := by
  refine ⟨by decide, ?_⟩
  unfold enters
  omega

end Talmud.TheGatheringAndTheOrderOfEntry
