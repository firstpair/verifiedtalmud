import VerifiedTalmud.Catalog
/-! 51a:8–9. The first flag marks a betrothal not given to consummation, the second Rava’s own principle. By his principle such a betrothal does not take effect, so he had no need of Rabba’s explanation. The first flag marks Rava’s own view, the second arguing from Rami bar Ḥama’s premise. Rava spoke according to Rami bar Ḥama. -/
namespace Talmud.RavaFollowingRamiBarHama
open Catalog

def paragraph8 : List String := ["ורבא", "למה", "ליה", "לשנויי", "כרבה", "תיפוק", "ליה", "קידושין", "שאין", "מסורין", "לביאה", "נינהו"]
def paragraph9 : List String := ["לדבריו", "דרמי", "בר", "חמא", "קאמר"]

def words : List String := paragraph8 ++ paragraph9
abbrev betrothalTakes (notForConsummation ravasPrinciple : Bool) : Bool := !(notForConsummation && ravasPrinciple)
abbrev explainedAs (ownView ramiView : Bool) : Bool := ramiView || ownView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ורבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 1 = ["כרבה"]) else
  if p = «rami-b-hama» then decide ((words.drop 13).take 3 = ["דרמי", "בר", "חמא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 5 = ["ורבא", "למה", "ליה", "לשנויי", "כרבה"]) ∧
    (betrothalTakes true true = false ∧ betrothalTakes false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 12).take 5 = ["לדבריו", "דרמי", "בר", "חמא", "קאמר"]) ∧
    (explainedAs o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavaFollowingRamiBarHama
