import VerifiedTalmud.Catalog
/-! 5a:15. No one stirs its blood; it is left until its form decays and goes out to be burned; the flags mark slaughter of the sin offering first and the guilt offering already offered. Rav Pappa; anyone the model marks as raising it is he. -/
namespace Talmud.RavPappaOnTheLepersSinOfferingFirst
open Catalog

def words : List String := ["מתיב", "רב", "פפא", "הקדים", "חטאתו", "לאשמו", "לא", "יהיה", "אחר", "ממרס", "בדמה", "אלא", "תעובר", "צורתה", "ותצא", "לבית", "השריפה"]

abbrev burned (sinFirst guiltDone : Bool) : Bool := sinFirst && !guiltDone
abbrev raised (p : Person) : Bool := decide (p = «rav-pappa»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "פפא"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 3 = ["ותצא", "לבית", "השריפה"]) ∧
    (burned true false = true ∧ burned false g = false ∧ burned s true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["מתיב", "רב", "פפא"]) ∧
    (∀ p : Person, raised p = true → p = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavPappaOnTheLepersSinOfferingFirst
