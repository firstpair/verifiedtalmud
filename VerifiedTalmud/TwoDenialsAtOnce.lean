import VerifiedTalmud.Catalog
/-! 32a:15. Times are whole units. Each witness is liable if no denial preceded his own. Rav Hisda attributes the mishna to Rabbi Yosei HaGelili, who holds that exact coincidence is possible, at 32a:16. When the two times differ, exactly one witness denied first. -/
namespace Talmud.TwoDenialsAtOnce
open Catalog

def words : List String := ["כפרו", "שניהן", "כאחת", "חייבין:", "הא", "אי", "אפשר", "לצמצם"]

def context32ap16 : List String := ["אמר", "רב", "חסדא", "הא", "מני", "ר'", "יוסי", "הגלילי", "היא", "דאמר", "אפשר", "לצמצם"]
abbrev first2167 (mine other : Nat) := mine ≤ other
def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context32ap16.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yose-hagelili» then decide ((context32ap16.drop 5).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 4 = ["כפרו", "שניהן", "כאחת", "חייבין:"]) ∧
    ((first2167 a b ∧ first2167 b a) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold first2167
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 4).take 4 = ["הא", "אי", "אפשר", "לצמצם"]) ∧
    (a ≠ b → (first2167 a b ↔ ¬ first2167 b a)) := by
  refine ⟨by decide, ?_⟩
  unfold first2167
  omega

end Talmud.TwoDenialsAtOnce
