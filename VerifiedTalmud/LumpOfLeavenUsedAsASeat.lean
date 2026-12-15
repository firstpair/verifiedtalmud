import VerifiedTalmud.Catalog
/-! 129a:6–7. Rava explains that when it first served, the limb served as wood (part of the body), not as food. The first flag marks service as wood, the second designation as a seat. Abaye cites the ruling that a lump of leaven designated for sitting is nullified as food. The flag marks the designation as a seat. -/
namespace Talmud.LumpOfLeavenUsedAsASeat
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "כששימש", "מעשה", "עץ", "שימש"]
def paragraph7 : List String := ["אמר", "אביי", "הרי", "אמרו", "כופת", "שאור", "שיחדה", "לישיבה", "בטלה"]

def words : List String := paragraph6 ++ paragraph7
abbrev food (usedAsWood designatedSeat : Bool) : Bool := !usedAsWood && !designatedSeat
abbrev cites (p : Person) (seat : Bool) : Bool := decide (p = «abaye») && seat

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["כששימש", "מעשה", "עץ", "שימש"]) ∧
    (food true s = false ∧ food false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 9 = ["אמר", "אביי", "הרי", "אמרו", "כופת", "שאור", "שיחדה", "לישיבה", "בטלה"]) ∧
    (cites «abaye» s = s ∧ food false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LumpOfLeavenUsedAsASeat
