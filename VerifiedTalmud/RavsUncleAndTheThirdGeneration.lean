import VerifiedTalmud.Catalog
/-! 28a:16–17. Number the uncle one, Rav two and Rav’s son three. Order by the higher generation number first, irrespective of the direction of testimony. Model only the combinations at issue. The objection asks how the further exclusion is justified. -/
namespace Talmud.RavsUncleAndTheThirdGeneration
open Catalog

def paragraph16 : List String := ["אמר", "רב", "אחי", "אבא", "לא", "יעיד", "לי", "הוא", "ובנו", "וחתנו", "אף", "אני", "לא", "אעיד", "לו", "אני", "ובני", "וחתני"]
def paragraph17 : List String := ["ואמאי", "הו\"ל", "שלישי", "בראשון", "ואנן", "שני", "בשני", "תנן", "שני", "בראשון", "תנן", "שלישי", "בראשון", "לא", "תנן"]

def words : List String := paragraph16 ++ paragraph17
abbrev speaker := «rav»
abbrev listed (higher lower : Nat) := higher = 2 ∧ (lower = 1 ∨ lower = 2)
abbrev extended (higher lower : Nat) := listed higher lower ∨ (higher = 3 ∧ lower = 1)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 10 = ["אמר", "רב", "אחי", "אבא", "לא", "יעיד", "לי", "הוא", "ובנו", "וחתנו"] ∧
     (words.drop 10).take 8 = ["אף", "אני", "לא", "אעיד", "לו", "אני", "ובני", "וחתני"]) ∧
    (speaker = «rav» ∧ listed 2 1 ∧ ¬ listed 3 1 ∧ extended 3 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 23).take 10 = ["שני", "בשני", "תנן", "שני", "בראשון", "תנן", "שלישי", "בראשון", "לא", "תנן"]) ∧
    ((extended a b ∧ ¬ listed a b) ↔ a = 3 ∧ b = 1) := by
  refine ⟨by decide, ?_⟩
  unfold extended listed
  omega

end Talmud.RavsUncleAndTheThirdGeneration
