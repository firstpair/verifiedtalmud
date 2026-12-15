import VerifiedTalmud.Catalog
import VerifiedTalmud.FiberMatch
/-! 27a:12. Read the introduction with 27b. Use its imported model of Rava’s alternative with wool and linen coded zero and one. The restriction concerns garment material. Apply the mismatch result from 27b. This is the alternative considered in the discussion, without attributing it to Rav Nahman bar Yitzhak. -/
namespace Talmud.NahmanIntroducesTheFringeQuestion
open Catalog

def words : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "אף", "כל"]

abbrev alternative := Talmud.FiberMatch.fiber «rava»
abbrev restricted (garment : Nat) := garment ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 7 = ["רב", "נחמן", "בר", "יצחק", "אמר", "אף", "כל"]) ∧
    ((alternative g g ∧ ¬ restricted g) ↔ 1 < g) := by
  refine ⟨by decide, ?_⟩
  simp [alternative,Talmud.FiberMatch.fiber,restricted]

theorem consequence (f g h : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 2 = ["אף", "כל"]) ∧
    (alternative f g → alternative f h → g ≠ h → f ≤ 1) := by
  refine ⟨by decide, ?_⟩
  exact Talmud.FiberMatch.mismatch f g h

end Talmud.NahmanIntroducesTheFringeQuestion
