import VerifiedTalmud.Catalog
/-! 58b:6–7. In the second answer everyone rejects Shmuel’s view, and the reason of Rabbi (Yehuda HaNasi) is that the Sages penalized the thief. The first flag marks Rabbi’s reasoning, the second the thief as against the owner. In the third answer everyone accepts Shmuel’s view, and Rabbi Yosei son of Rabbi Yehuda reasons that the Sages penalized the owner, who should not have left his produce untithed. -/
namespace Talmud.PenaltyOnTheThiefOrTheOwner
open Catalog

def paragraph6 : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "לית", "להו", "דשמואל", "והכא", "היינו", "טעמא", "דרבי", "דקנסוהו", "רבנן", "לגנב"]
def paragraph7 : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "אית", "להו", "דשמואל", "והכא", "היינו", "טעמא", "דרבי", "יוסי", "בר'", "יהודה", "דקנסוהו", "רבנן", "לבעל", "הבית", "דלא", "איבעי", "ליה", "לשהויה", "לטיבליה"]

def words : List String := paragraph6 ++ paragraph7
abbrev penalized (rabbiView isThief : Bool) : Bool := if rabbiView then isThief else !isThief

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["טעמא", "דרבי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 3 = ["לית", "להו", "דשמואל"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 24).take 4 = ["דרבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 11).take 3 = ["דקנסוהו", "רבנן", "לגנב"]) ∧
    (penalized true true = true ∧ penalized true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 28).take 4 = ["דקנסוהו", "רבנן", "לבעל", "הבית"]) ∧
    (penalized false t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PenaltyOnTheThiefOrTheOwner
