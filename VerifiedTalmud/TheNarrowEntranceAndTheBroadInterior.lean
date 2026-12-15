import VerifiedTalmud.Catalog
/-! 100a:1–2. Use a family of counterexamples of increasing width to illustrate the rejection of a uniformly narrow interior. Count the repeated opening across both paragraphs and distinguish the three Isaiah citations from the closing citation. -/
namespace Talmud.TheNarrowEntranceAndTheBroadInterior
open Catalog

def paragraph1 : List String := ["בתוכה", "ושמא", "תאמר", "כשם", "שפיה", "צר", "כך", "כולה", "צרה", "תלמוד", "לומר", "(ישעיהו", "ל,", "לג)", "העמיק", "הרחיב"]
def paragraph2 : List String := ["ושמא", "תאמר", "למלך", "לא", "הוכנה", "תלמוד", "לאמר", "(ישעיהו", "ל,", "לג)", "גם", "היא", "למלך", "הוכן", "ושמא", "תאמר", "אין", "בה", "עצים", "תלמוד", "לאמר", "(ישעיהו", "ל,", "לג)", "מדורתה", "אש", "ועצים", "הרבה", "ושמא", "תאמר", "זה", "הוא", "שכרה", "תלמוד", "לומר", "(איוב", "לו,", "טז)", "ונחת", "שולחנך", "מלא", "דשן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev wider60 (mouth interior : Nat) := mouth < interior
abbrev objections60 := words.count "ושמא"

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 11).take 1 = ["(ישעיהו"]) else
  if p = «book-of-job» then decide ((words.drop 51).take 1 = ["(איוב"]) else
  false

theorem textualCase (w d : Nat) :
    (inPassage «isaiah» = true ∧
     inPassage «book-of-job» = true ∧
     (words.drop 3).take 6 = ["כשם", "שפיה", "צר", "כך", "כולה", "צרה"] ∧
     (words.drop 14).take 2 = ["העמיק", "הרחיב"]) ∧
    (wider60 w (w+d+1)) := by
  refine ⟨by decide, ?_⟩
  unfold wider60
  omega

theorem consequence  :
    (inPassage «isaiah» = true ∧
     inPassage «book-of-job» = true ∧
     (words.drop 26).take 4 = ["גם", "היא", "למלך", "הוכן"] ∧
     (words.drop 40).take 4 = ["מדורתה", "אש", "ועצים", "הרבה"] ∧
     (words.drop 54).take 4 = ["ונחת", "שולחנך", "מלא", "דשן:"]) ∧
    (objections60 = 4 ∧ words.count "(ישעיהו" = 3 ∧ words.count "(איוב" = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheNarrowEntranceAndTheBroadInterior
