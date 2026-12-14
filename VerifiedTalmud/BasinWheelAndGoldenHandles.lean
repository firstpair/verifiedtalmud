import VerifiedTalmud.Catalog
/-! 37a:16–17. A wheel that sank the basin into the pit. The Mishnah gives the purpose: water left overnight would otherwise be disqualified. He made the handles of the vessels of gold; the question is why the vessels themselves were not made of gold. -/
namespace Talmud.BasinWheelAndGoldenHandles
open Catalog

def paragraph16 : List String := ["ואף", "הוא", "עשה", "מוכני", "לכיור", "וכו'", "מאי", "מוכני", "אמר", "אביי", "גילגלא", "דהוה", "משקעא", "ליה"]
def paragraph17 : List String := ["מונבז", "המלך", "עשה", "כל", "ידות", "הכלים", "וכו'", "נעבדינהו", "לדידהו", "דזהב"]

def words : List String := paragraph16 ++ paragraph17
abbrev waterFit (leftOvernight sunkInPit : Bool) := !leftOvernight || sunkInPit
abbrev questioned (handlesGold vesselsGold : Bool) := handlesGold && !vesselsGold

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 3 = ["אמר", "אביי", "גילגלא"]) else
  if p = «munbaz» then decide ((words.drop 14).take 2 = ["מונבז", "המלך"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «munbaz» = true ∧
     (words.drop 10).take 4 = ["גילגלא", "דהוה", "משקעא", "ליה"]) ∧
    (waterFit true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «munbaz» = true ∧
     (words.drop 21).take 3 = ["נעבדינהו", "לדידהו", "דזהב"]) ∧
    (questioned h v = true ↔ h = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases v <;> decide

end Talmud.BasinWheelAndGoldenHandles
