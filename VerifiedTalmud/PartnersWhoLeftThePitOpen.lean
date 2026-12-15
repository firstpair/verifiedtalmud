import VerifiedTalmud.Catalog
/-! 51a:13–14. The first flag marks the second partner to pass, the second that he left it uncovered. The second one who passed and did not cover it is liable. The first flag marks a pit on one’s own property (declared ownerless), the second Rabbi Akiva’s view (כר"ע). He holds one is liable even for a pit on his own property, so the case is found in a shared courtyard. -/
namespace Talmud.PartnersWhoLeftThePitOpen
open Catalog

def paragraph13 : List String := ["מתני׳", "בור", "של", "שני", "שותפין", "עבר", "עליו", "הראשון", "ולא", "כסהו", "והשני", "ולא", "כסהו", "השני", "חייב:"]
def paragraph14 : List String := ["גמ׳", "אמרי", "בור", "של", "שני", "שותפין", "היכי", "משכחת", "לה", "הניחא", "אי", "סבירא", "לן", "כר\"ע", "דאמר", "בור", "ברשותו", "חייב", "משכחת", "לה", "בחצר", "של", "שניהם", "ובור", "של", "שניהם", "והפקירו", "רשותן", "ולא", "הפקירו", "בורן"]

def words : List String := paragraph13 ++ paragraph14
abbrev liable (isSecond leftOpen : Bool) : Bool := isSecond && leftOpen
abbrev pitInOwnDomain (ownProperty akiva : Bool) : Bool := !ownProperty || akiva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 28).take 1 = ["כר\"ע"]) else
  false

theorem textualCase (s o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 8 = ["עבר", "עליו", "הראשון", "ולא", "כסהו", "והשני", "ולא", "כסהו"]) ∧
    (liable s o = true ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence (p a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 4 = ["דאמר", "בור", "ברשותו", "חייב"]) ∧
    (pitInOwnDomain p a = true ↔ p = false ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.PartnersWhoLeftThePitOpen
