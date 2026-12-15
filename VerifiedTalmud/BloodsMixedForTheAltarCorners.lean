import VerifiedTalmud.Catalog
/-! 58a:3. No: the verse says “once”, so the two bloods are mixed; the flags mark the bull’s blood and the goat’s blood. Rabbi Yoshiya; anyone the model marks as followed is he. -/
namespace Talmud.BloodsMixedForTheAltarCorners
open Catalog

def words : List String := ["תניא", "אידך", "ולקח", "מדם", "הפר", "ומדם", "השעיר", "שיהיו", "מעורבין", "זה", "בזה", "אתה", "אומר", "שיהיו", "מעורבין", "זה", "בזה", "או", "אינו", "אלא", "מזה", "בפני", "עצמו", "ומזה", "בפני", "עצמו", "תלמוד", "לומר", "אחת", "וסתמא", "כרבי", "יאשיה"]

abbrev mixed (bull goat : Bool) : Bool := bull && goat
abbrev followed (p : Person) : Bool := decide (p = «rabbi-yoshiah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 30).take 2 = ["כרבי", "יאשיה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 7).take 4 = ["שיהיו", "מעורבין", "זה", "בזה"]) ∧
    (mixed true true = true ∧ mixed true false = false ∧ mixed false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 29).take 3 = ["וסתמא", "כרבי", "יאשיה"]) ∧
    (∀ p : Person, followed p = true → p = «rabbi-yoshiah») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.BloodsMixedForTheAltarCorners
