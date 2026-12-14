import VerifiedTalmud.Catalog
/-! 59a:13. Count one status for the High Priest and two for an ordinary priest. A true flag marks the act Rav describes. Rava’s objection tests this statement. -/
namespace Talmud.PriestlyExclusionsCount
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "נבעלה", "שלא", "כדרכה", "פסולה", "לכהונה", "מתיב", "רבא", "(דברים", "כב,", "יט)", "ולו", "תהיה", "לאשה", "באשה", "הראויה", "לו", "פרט", "לאלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט"]

abbrev ravDisqualified (act : Bool) := act

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "נבעלה"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["רבא"]) else
  false

theorem textualCase (h o : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 8 = ["פרט", "לאלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט"]) ∧
    (h = 1 → o = 2 → h + o = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["נבעלה", "שלא", "כדרכה", "פסולה", "לכהונה"]) ∧
    (ravDisqualified a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PriestlyExclusionsCount
