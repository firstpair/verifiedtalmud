import VerifiedTalmud.Catalog
/-! 39b:5–6. Shares are counted in sixths of the estate. Abaye gives half to the surviving sister and appoints a guardian over half; Rava appoints a guardian over the whole. In sixths: a third to the sister, a third to the child, and of the remaining third a sixth to the sister and a sixth under a guardian. The parts make up the whole. -/
namespace Talmud.CaptiveGrandmotherEstate
open Catalog

def paragraph5 : List String := ["אמר", "אביי", "הלכך", "פלגא", "יהבינא", "לה", "לאחתא", "ואידך", "פלגא", "מוקמינן", "ליה", "אפוטרופא", "לינוקא", "רבא", "אמר", "מגו", "דמוקמינן", "אפוטרופא", "לפלגא", "מוקמינן", "ליה", "אפוטרופא", "לאידך", "פלגא"]
def paragraph6 : List String := ["לסוף", "שמעו", "דשכיבא", "סבתא", "אמר", "אביי", "תילתא", "יהבינן", "לה", "לאחתא", "ותילתא", "יהבינן", "ליה", "לינוקא", "ואידך", "תילתא", "יהבינן", "דנקא", "לאחתא", "ואידך", "דנקא", "מוקמינן", "ליה", "אפוטרופא", "לינוקא", "רבא", "אמר", "מגו", "דמוקים", "אפוטרופא", "לדנקא", "מוקמינן", "נמי", "אפוטרופא", "לאידך", "דנקא"]

def words : List String := paragraph5 ++ paragraph6
abbrev guardedSixths (ravaView : Bool) : Nat := if ravaView then 6 else 3
abbrev abayeAfterDeath : List Nat := [2, 2, 1, 1]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "הלכך"]) else
  if p = «rava» then decide ((words.drop 13).take 3 = ["רבא", "אמר", "מגו"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 5 = ["מוקמינן", "ליה", "אפוטרופא", "לאידך", "פלגא"]) ∧
    (guardedSixths false = 3 ∧ guardedSixths true = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 4 = ["תילתא", "יהבינן", "לה", "לאחתא"]) ∧
    (abayeAfterDeath.foldl (· + ·) 0 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CaptiveGrandmotherEstate
