import VerifiedTalmud.Catalog
/-! 62b:5. The Gemara calls it a deflection. The flag distinguishes a deflection from the reason offered by the narrator. The account links Rav Sheshet’s loss of fertility to Rav Huna’s lecture. The pair distinguishes the affected person and lecturer without making a medical claim. -/
namespace Talmud.RavSheshetDeflectsTheSuggestion
open Catalog

def words : List String := ["התם", "דחויי", "קמדחי", "להו", "דרב", "ששת", "איעקר", "מפירקיה", "דרב", "הונא"]

abbrev participants : Person × Person := («rav-sheshet», «rav-huna»)
abbrev explains (deflection : Bool) := !deflection

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 4).take 2 = ["דרב", "ששת"]) else
  if p = «rav-huna» then decide ((words.drop 8).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 4 = ["התם", "דחויי", "קמדחי", "להו"]) ∧
    (participants.1 = «rav-sheshet» ∧ explains true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 4).take 6 = ["דרב", "ששת", "איעקר", "מפירקיה", "דרב", "הונא"]) ∧
    (participants.2 = «rav-huna» ∧ participants.1 ≠ participants.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavSheshetDeflectsTheSuggestion
