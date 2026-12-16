import VerifiedTalmud.Catalog
/-! 38b:7–8. Express the whole property as twice a unit amount. While the woman lives, the competing doubtful claim cannot displace her possession. After death the two components represent the two sets of heirs. Their shares are equal and exhaust the estate. -/
namespace Talmud.CertaintyDuringLifeAndDivisionAmongHeirs
open Catalog

def paragraph7 : List String := ["אלא", "אמר", "רבה", "אידי", "ואידי", "דנפלה", "כשהיא", "נשואה", "וזיקת", "נשואה", "עושה", "ספק", "נשואה", "רישא", "דאיהי", "קיימא", "הוה", "לה", "איהי", "ודאי", "ואינהו", "ספק", "ואין", "ספק", "מוציא", "מידי", "ודאי"]
def paragraph8 : List String := ["סיפא", "דמתה", "הללו", "באין", "לירש", "והללו", "באין", "לירש", "ויחלוקו"]

def words : List String := paragraph7 ++ paragraph8
abbrev claims127 (alive : Bool) (halfValue : Nat) := if alive then (2*halfValue,0) else (halfValue,halfValue)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["רבה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 3 = ["אלא", "אמר", "רבה"] ∧
     (words.drop 22).take 5 = ["ואין", "ספק", "מוציא", "מידי", "ודאי"]) ∧
    (claims127 true n = (2*n,0)) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 27).take 9 = ["סיפא", "דמתה", "הללו", "באין", "לירש", "והללו", "באין", "לירש", "ויחלוקו"]) ∧
    ((claims127 false n).1 = (claims127 false n).2 ∧ (claims127 false n).1 + (claims127 false n).2 = 2*n) := by
  refine ⟨by decide, ?_⟩
  simp [claims127]; omega

end Talmud.CertaintyDuringLifeAndDivisionAmongHeirs
