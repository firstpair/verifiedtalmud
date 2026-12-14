import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49a:1–3. The flag marks a needle that pierced through to both sides. True records a ruling that the animal is fit. The opposing ruling is by Huna Mar son of Rav Idi, who is not modeled. -/
namespace Talmud.NeedleInLiverDuct
open Catalog

def paragraph1 : List String := ["בעובי", "בית", "הכוסות", "מצד", "אחד", "כשרה", "משני", "צדדין", "טרפה", "ולא", "אמרינן", "ליחזי", "אי", "קופא", "לבר", "אי", "קופא", "לגיו"]
def paragraph2 : List String := ["אמרי", "התם", "כיון", "דאיכא", "אוכלים", "ומשקים", "אימא", "אוכלים", "ומשקים", "דחקוה"]
def paragraph3 : List String := ["ההוא", "מחטא", "דאישתכח", "בסמפונא", "רבה", "דכבדא", "הונא", "מר", "בריה", "דרב", "אידי", "טריף", "רב", "אדא", "בר", "מניומי", "מכשר", "אתו", "שיילוה", "לרבינא", "אמר", "להו", "שקילו", "גלימא", "דטרופאי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev tereifa (bothSides : Bool) := bothSides
abbrev ruling (p : Person) : Option Bool := if p = «rav-adda-b-minyomi» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-minyomi» then decide ((words.drop 41).take 3 = ["אדא", "בר", "מניומי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-adda-b-minyomi» = true ∧
     (words.drop 3).take 6 = ["מצד", "אחד", "כשרה", "משני", "צדדין", "טרפה"]) ∧
    (tereifa b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-adda-b-minyomi» = true ∧
     (words.drop 40).take 5 = ["רב", "אדא", "בר", "מניומי", "מכשר"]) ∧
    (ruling «rav-adda-b-minyomi» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeedleInLiverDuct
