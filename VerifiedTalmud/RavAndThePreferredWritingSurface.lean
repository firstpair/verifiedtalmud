import VerifiedTalmud.Catalog
/-! 79b:3. Add Rav’s permission to use the second surface for tefillin to the preferred pairings of document and surface. The only extra case this adds to those pairings is tefillin on dukhsustos. The model leaves other possible permissions aside. The expanded permission relation distinguishes the documents on klaf alone. Preference distinguishes the two on either surface. This describes the proposed reconciliation at this stage of the discussion. -/
namespace Talmud.RavAndThePreferredWritingSurface
open Catalog

def words : List String := ["אמר", "רב", "דוכסוסטוס", "הרי", "היא", "כקלף", "מה", "קלף", "כותבין", "עליו", "תפילין", "אף", "דוכסוסטוס", "כותבין", "עליו", "תפילין", "תנן", "קלף", "כדי", "לכתוב", "פרשה", "קטנה", "שבתפילין", "שהיא", "שמע", "ישראל", "(קלף", "אין", "דוכסוסטוס", "לא)", "למצוה", "ת\"ש", "הלכה", "למשה", "מסיני", "תפילין", "על", "הקלף", "ומזוזה", "על", "דוכסוסטוס", "קלף", "במקום", "בשר", "דוכסוסטוס", "במקום", "שיער", "למצו'"]

def ideal (tefillin klaf : Bool) := tefillin == klaf
def usable (tefillin klaf : Bool) := ideal tefillin klaf || tefillin

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «moses» then decide ((words.drop 33).take 1 = ["למשה"]) else
  false

theorem textualCase (t k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     (words.drop 2).take 4 = ["דוכסוסטוס", "הרי", "היא", "כקלף"] ∧
     (words.drop 35).take 6 = ["תפילין", "על", "הקלף", "ומזוזה", "על", "דוכסוסטוס"] ∧
     (words.drop 30).take 1 = ["למצוה"]) ∧
    ((usable t k = true ∧ ideal t k = false) ↔ t = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     (words.drop 11).take 5 = ["אף", "דוכסוסטוס", "כותבין", "עליו", "תפילין"] ∧
     (words.drop 23).take 3 = ["שהיא", "שמע", "ישראל"] ∧
     (words.drop 32).take 3 = ["הלכה", "למשה", "מסיני"]) ∧
    ((usable true k ≠ usable false k ↔ k = true) ∧ ideal true k ≠ ideal false k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RavAndThePreferredWritingSurface
