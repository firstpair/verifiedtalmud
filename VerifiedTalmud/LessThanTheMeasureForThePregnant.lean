import VerifiedTalmud.Catalog
/-! 13a:13–14. The pregnant woman is permitted to eat, even a large amount, because of the danger; any amount is allowed. The milk should render it impure; the Gemara must explain. The first flag is that the mother is pregnant; the second that there is danger. -/
namespace Talmud.LessThanTheMeasureForThePregnant
open Catalog

def paragraph13 : List String := ["קתני", "התירו", "לה", "לעוברה", "לאכול", "פחות", "מכשיעור", "מפני", "הסכנה", "מפני", "הסכנה", "אפילו", "טובא", "נמי", "תיכול", "אמר", "רב", "פפא", "הכי", "קתני", "הותרו", "לה", "לעוברה", "פחות", "מכשיעור", "אפילו", "טובא", "מפני", "הסכנה"]
def paragraph14 : List String := ["קתני", "התירו", "למגע", "טמא", "מת", "להניק", "את", "בנה", "ובנה", "טהור", "אמאי", "טהור", "כיון", "דיינק", "חלב", "איטמי", "ליה", "מחלב"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayEat (pregnant danger : Bool) (amount : Nat) : Bool := pregnant && danger

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 16).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 20).take 9 = ["הותרו", "לה", "לעוברה", "פחות", "מכשיעור", "אפילו", "טובא", "מפני", "הסכנה"]) ∧
    (mayEat true true 1000 = true ∧ mayEat true false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 39).take 8 = ["אמאי", "טהור", "כיון", "דיינק", "חלב", "איטמי", "ליה", "מחלב"]) ∧
    (mayEat p false 0 = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LessThanTheMeasureForThePregnant
