import VerifiedTalmud.Catalog
/-! 20a:6. Rav Giddel used to sit at the gates of the immersion sites and instruct the women; asked whether he did not fear the evil inclination, he said he did not. The flag marks fear of the inclination. He answered that they looked to him like white geese, so he had nothing to fear. The model ties his sitting there to that answer. -/
namespace Talmud.RavGiddelAtTheImmersionGates
open Catalog

def words : List String := ["רב", "גידל", "הוה", "רגיל", "דהוה", "קא", "אזיל", "ויתיב", "אשערי", "דטבילה", "אמר", "להו", "הכי", "טבילו", "והכי", "טבילו", "אמרי", "ליה", "רבנן", "לא", "קא", "מסתפי", "מר", "מיצר", "הרע", "אמר", "להו", "דמיין", "באפאי", "כי", "קאקי", "חיורי"]

abbrev sitsAtGate (p : Person) (fearsInclination : Bool) : Bool := decide (p = «rav-giddel») && !fearsInclination
abbrev seesGeese (p : Person) (whiteGeese : Bool) : Bool := decide (p = «rav-giddel») && whiteGeese

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 0).take 2 = ["רב", "גידל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-giddel» = true ∧
     (words.drop 0).take 10 = ["רב", "גידל", "הוה", "רגיל", "דהוה", "קא", "אזיל", "ויתיב", "אשערי", "דטבילה"]) ∧
    (sitsAtGate «rav-giddel» f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-giddel» = true ∧
     (words.drop 27).take 5 = ["דמיין", "באפאי", "כי", "קאקי", "חיורי"]) ∧
    (sitsAtGate «rav-giddel» (!seesGeese «rav-giddel» g) = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RavGiddelAtTheImmersionGates
