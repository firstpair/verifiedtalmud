import VerifiedTalmud.Catalog
/-! 79a:10. Use handbreadths. Meeting the mat dimensions entails meeting the hide, sack and garment dimensions. Each material retains its own criterion. Apply the answer’s restricted transfer of the five-handbreadth measure to kortovela. Compare a square piece against the four required for sackcloth. -/
namespace Talmud.TheFourSquareMeasures
open Catalog

def words : List String := ["והתנן", "הבגד", "שלשה", "על", "שלשה", "למדרס", "השק", "ד'", "על", "ד'", "העור", "ה'", "על", "ה'", "מפץ", "ו'", "על", "ו'", "בין", "למדרס", "בין", "למת", "ותאני", "עלה", "הבגד", "והשק", "והעור", "כשיעור", "לטומאה", "כך", "שיעור", "להוצאה", "ההוא", "בקורטובלא:"]

abbrev square246 (side x y : Nat) := side ≤ x ∧ side ≤ y

theorem textualCase (x y : Nat) :
    ((words.drop 1).take 17 = ["הבגד", "שלשה", "על", "שלשה", "למדרס", "השק", "ד'", "על", "ד'", "העור", "ה'", "על", "ה'", "מפץ", "ו'", "על", "ו'"]) ∧
    (square246 6 x y → square246 5 x y ∧ square246 4 x y ∧ square246 3 x y) := by
  refine ⟨by decide, ?_⟩
  unfold square246
  omega

theorem consequence (n : Nat) :
    ((words.drop 24).take 10 = ["הבגד", "והשק", "והעור", "כשיעור", "לטומאה", "כך", "שיעור", "להוצאה", "ההוא", "בקורטובלא:"]) ∧
    ((square246 4 n n ∧ ¬ square246 5 n n) ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold square246
  omega

end Talmud.TheFourSquareMeasures
