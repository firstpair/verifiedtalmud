import VerifiedTalmud.Catalog
/-! 42a:10. The flags mark kneading in the sun and kneading with water warmed by the sun. Rava forbids both, since warmth hastens leavening. One vessel is for moistening the loaves and one for cooling her hands, so two in all. -/
namespace Talmud.KneadingMatzaInTheSun
open Catalog

def words : List String := ["דרש", "רבא", "אשה", "לא", "תלוש", "בחמה", "ולא", "בחמי", "חמה", "ולא", "במים", "הגרופין", "מן", "המולייר", "ולא", "תגביה", "ידה", "מן", "התנור", "עד", "שתגמור", "את", "כל", "הפת", "(וצריך)", "שני", "כלים", "אחד", "שמקטפת", "בו", "ואחד", "שמצננת", "בו", "את", "ידיה"]

abbrev mayKnead (inSun sunWarmedWater : Bool) : Bool := !inSun && !sunWarmedWater
abbrev vesselsNeeded (forMoistening forCooling : Nat) : Nat := forMoistening + forCooling

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["אשה", "לא", "תלוש", "בחמה", "ולא", "בחמי", "חמה"]) ∧
    (mayKnead s w = true ↔ s = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 10 = ["שני", "כלים", "אחד", "שמקטפת", "בו", "ואחד", "שמצננת", "בו", "את", "ידיה"]) ∧
    (a = 1 → b = 1 → vesselsNeeded a b = 2) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1
  subst h2
  rfl

end Talmud.KneadingMatzaInTheSun
