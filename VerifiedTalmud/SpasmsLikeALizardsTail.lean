import VerifiedTalmud.Catalog
/-! 142b:2. The first flag marks the three spasms of the fetus after its mother died, the second that they are mere reflexes. Taken as signs of life, they would show it outlived her. They are like the twitching of a lizard’s severed tail, not a sign of life. -/
namespace Talmud.SpasmsLikeALizardsTail
open Catalog

def words : List String := ["למימרא", "דהוא", "מיית", "ברישא", "והא", "הוה", "עובדא", "ופרכס", "תלתא", "פרכוסי", "אמר", "מר", "בר", "רב", "אשי", "מידי", "דהוה", "אזנב", "הלטאה", "שמפרכסת"]

abbrev showsLife (spasms lizardLike : Bool) : Bool := spasms && !lizardLike

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 11).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 7).take 3 = ["ופרכס", "תלתא", "פרכוסי"]) ∧
    (showsLife s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 10).take 10 = ["אמר", "מר", "בר", "רב", "אשי", "מידי", "דהוה", "אזנב", "הלטאה", "שמפרכסת"]) ∧
    (showsLife s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SpasmsLikeALizardsTail
