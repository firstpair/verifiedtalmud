import VerifiedTalmud.Catalog
/-! 31a:5–6. Rank 0 is the king’s daughter, 1 the High Priest’s, 2 the deputy’s, 3 the anointed for war’s, 4 an ordinary priest’s; each borrows from the next. All of them, even those folded and lying in a chest that no one has worn. -/
namespace Talmud.WhiteGarmentsBorrowedOnTheFifteenth
open Catalog

def paragraph5 : List String := ["שבהן", "בנות", "ירושלים", "כו':", "ת\"ר", "בת", "מלך", "שואלת", "מבת", "כהן", "גדול", "בת", "כהן", "גדול", "מבת", "סגן", "ובת", "סגן", "מבת", "משוח", "מלחמה", "ובת", "משוח", "מלחמה", "מבת", "כהן", "הדיוט", "וכל", "ישראל", "שואלין", "זה", "מזה", "כדי", "שלא", "יתבייש", "את", "מי", "שאין", "לו:"]
def paragraph6 : List String := ["כל", "הכלים", "טעונין", "טבילה", "אמר", "רבי", "אלעזר", "אפילו", "מקופלין", "ומונחין", "בקופסא:"]

def words : List String := paragraph5 ++ paragraph6
abbrev borrowsFromNext (rank : Nat) : Nat := rank + 1
abbrev needsImmersion (borrowedGarment unworn : Bool) := borrowedGarment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 43).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (r : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 6 = ["בת", "מלך", "שואלת", "מבת", "כהן", "גדול"]) ∧
    (r < 4 → borrowsFromNext r ≤ 4 ∧ borrowsFromNext 0 = 1) := by
  refine ⟨by decide, ?_⟩
  unfold borrowsFromNext
  omega

theorem consequence (u : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 39).take 10 = ["כל", "הכלים", "טעונין", "טבילה", "אמר", "רבי", "אלעזר", "אפילו", "מקופלין", "ומונחין"]) ∧
    (needsImmersion true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.WhiteGarmentsBorrowedOnTheFifteenth
