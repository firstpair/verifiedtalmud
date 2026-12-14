import VerifiedTalmud.Catalog
/-! 112b:13–14. A true flag marks Jerusalem. Rav Yosef uses this in his objection. The reply sets the baraita in a case where the tithe became impure. -/
namespace Talmud.SecondTitheInCondemnedCity
open Catalog

def paragraph13 : List String := ["מתיב", "רב", "יוסף", "מעשר", "שני", "וכתבי", "הקדש", "יגנזו", "במאי", "עסקינן", "אילימא", "בירושלים", "מי", "הויא", "עיר", "הנדחת", "והתניא", "עשרה", "דברים", "נאמרו", "בירושלים", "וזו", "אחת", "מהן", "אינה", "נעשית", "עיר", "הנדחת", "ואלא", "בעיר", "אחרת", "ואסקוהו", "לגוה", "הא", "קלטוהו", "מחיצות"]
def paragraph14 : List String := ["אלא", "לאו", "בגבולין", "וקתני", "יגנזו", "לא", "לעולם", "דעיר", "אחרת", "ואסקוהו", "לגוה", "והכא", "במאי", "עסקינן", "שנטמא"]

def words : List String := paragraph13 ++ paragraph14
abbrev canBeCondemned (jerusalem : Bool) := !jerusalem
abbrev hidden (impure : Bool) := impure

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 4 = ["אינה", "נעשית", "עיר", "הנדחת"]) ∧
    (canBeCondemned j = true ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 47).take 4 = ["והכא", "במאי", "עסקינן", "שנטמא"]) ∧
    (hidden i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SecondTitheInCondemnedCity
