import VerifiedTalmud.Catalog
/-! 68b:18. The aligned text identifies the reading under examination as Rabbi Meir’s. Time is discrete and the residents are instructed to act first. The question asks whether prior use protects the residents from a later prohibition. Only the temporal premise is proved here. -/
namespace Talmud.WhoUsedTheAlleyFirst
open Catalog

def words : List String := ["אמר", "מר", "הוציאו", "מה", "שאתם", "מוציאין", "והכניסו", "מה", "שאתם", "מכניסין", "עד", "שלא", "יוציא", "התועב", "הזה", "ויאסר", "עליכם", "למימרא", "דכי", "מפקי", "אינהו", "והדר", "מפיק", "איהו", "לא", "אסר"]

abbrev earlier596 (residents other : Nat) := residents < other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 17).take 1 = ["למימרא"]) else
  false

theorem textualCase (r s : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 15 = ["הוציאו", "מה", "שאתם", "מוציאין", "והכניסו", "מה", "שאתם", "מכניסין", "עד", "שלא", "יוציא", "התועב", "הזה", "ויאסר", "עליכם"]) ∧
    (earlier596 r s ↔ r+1 ≤ s) := by
  refine ⟨by decide, ?_⟩
  unfold earlier596
  omega

theorem consequence (r s d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 9 = ["למימרא", "דכי", "מפקי", "אינהו", "והדר", "מפיק", "איהו", "לא", "אסר"]) ∧
    (earlier596 r s → earlier596 r (s+d)) := by
  refine ⟨by decide, ?_⟩
  unfold earlier596
  omega

end Talmud.WhoUsedTheAlleyFirst
