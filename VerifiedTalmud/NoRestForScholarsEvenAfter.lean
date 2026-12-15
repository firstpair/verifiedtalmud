import VerifiedTalmud.Catalog
/-! 29a:5–6. One who goes from the synagogue to the study hall, or from the study hall to the synagogue. The flags mark the two directions; either suffices. They have no rest, even in the World-to-Come, for they “go from strength to strength”. The first flag marks a Torah scholar, the second the World-to-Come. -/
namespace Talmud.NoRestForScholarsEvenAfter
open Catalog

def paragraph5 : List String := ["ואמר", "רבי", "לוי", "כל", "היוצא", "מבית", "הכנסת", "לבית", "המדרש", "ומבית", "המדרש", "לבית", "הכנסת", "זוכה", "ומקבל", "פני", "שכינה", "שנאמר", "(תהלים", "פד,", "ח)", "ילכו", "מחיל", "אל", "חיל", "יראה", "אל", "אלהים", "בציון"]
def paragraph6 : List String := ["אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "תלמידי", "חכמים", "אין", "להם", "מנוחה", "אפילו", "לעולם", "הבא", "שנאמר", "ילכו", "מחיל", "אל", "חיל", "יראה", "אל", "אלהים", "בציון:"]

def words : List String := paragraph5 ++ paragraph6
abbrev merits (synagogueToHall hallToSynagogue : Bool) : Bool := synagogueToHall || hallToSynagogue
abbrev rests (scholar worldToCome : Bool) : Bool := !scholar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "לוי"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 29).take 5 = ["אמר", "רב", "חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 34).take 3 = ["אמר", "רב", "תלמידי"]) else
  false

theorem textualCase (s h : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 4 = ["זוכה", "ומקבל", "פני", "שכינה"]) ∧
    (merits true h = true ∧ merits s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 8 = ["תלמידי", "חכמים", "אין", "להם", "מנוחה", "אפילו", "לעולם", "הבא"]) ∧
    (rests true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NoRestForScholarsEvenAfter
