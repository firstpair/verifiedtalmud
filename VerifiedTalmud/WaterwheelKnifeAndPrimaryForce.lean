import VerifiedTalmud.Catalog
/-! 16a:2–4. The first flag says the knife is fixed to a waterwheel (otherwise a potter’s wheel), the second that the stroke came from the person’s primary force. With a potter’s wheel the slaughter is valid; with a waterwheel driven by the water alone it is not. The first flag says the victim was bound, the second that the water struck by the primary force of the diversion. Rav Pappa holds him liable, for these are his arrows; by a secondary force it is mere indirect causation. -/
namespace Talmud.WaterwheelKnifeAndPrimaryForce
open Catalog

def paragraph2 : List String := ["אמר", "מר", "השוחט", "במוכני", "שחיטתו", "כשרה", "והתניא", "שחיטתו", "פסולה", "ל\"ק", "הא", "בסרנא", "דפחרא", "הא", "בסרנא", "דמיא"]
def paragraph3 : List String := ["ואיבעית", "אימא", "הא", "והא", "בסרנא", "דמיא", "ולא", "קשיא", "הא", "בכח", "ראשון", "הא", "בכח", "שני"]
def paragraph4 : List String := ["וכי", "הא", "דאמר", "רב", "פפא", "האי", "מאן", "דכפתיה", "לחבריה", "ואשקיל", "עליה", "בידקא", "דמיא", "ומית", "חייב", "מ\"ט", "גירי", "דידיה", "הוא", "דאהני", "ביה", "וה\"מ", "בכח", "ראשון", "אבל", "בכח", "שני", "גרמא", "בעלמא", "הוא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev validSlaughter (waterWheel primaryForce : Bool) : Bool := !waterWheel || primaryForce
abbrev liableForDeath (boundVictim primaryForce : Bool) : Bool := boundVictim && primaryForce

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 33).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 10).take 6 = ["הא", "בסרנא", "דפחרא", "הא", "בסרנא", "דמיא"]) ∧
    (validSlaughter false f = true ∧ validSlaughter true false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 54).take 6 = ["אבל", "בכח", "שני", "גרמא", "בעלמא", "הוא"]) ∧
    (liableForDeath true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WaterwheelKnifeAndPrimaryForce
