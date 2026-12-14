import VerifiedTalmud.Catalog
/-! 22a:3. Number the days of mourning from one. An arrival is within three days or after them. Rav’s instruction lets those who came within three days count with the others. -/
namespace Talmud.ArrivalWithinThreeDays
open Catalog

def words : List String := ["לא", "קשיא", "הא", "דאתא", "בגו", "תלתא", "והא", "דלא", "אתא", "בגו", "תלתא", "כי", "הא", "דאמר", "להו", "רב", "לבני", "הצלפוני", "דאתו", "בגו", "תלתא", "לימנו", "בהדייכו", "דלא", "אתו", "בגו", "תלתא", "לימנו", "לנפשיהו"]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 14).take 2 = ["להו", "רב"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 9 = ["הא", "דאתא", "בגו", "תלתא", "והא", "דלא", "אתא", "בגו", "תלתא"]) ∧
    ((d ≤ 3 ∨ 3 < d) ∧ ¬ (d ≤ 3 ∧ 3 < d)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 18).take 11 = ["דאתו", "בגו", "תלתא", "לימנו", "בהדייכו", "דלא", "אתו", "בגו", "תלתא", "לימנו", "לנפשיהו"]) ∧
    (a ≤ 3 → 3 < b → a < b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ArrivalWithinThreeDays
