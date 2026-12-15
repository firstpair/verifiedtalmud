import VerifiedTalmud.Catalog
/-! 175a:1–2. The suggested motive for understating wealth leaves a bare admission in doubt. Huna’s case adds the creditor’s note. Test the conjunction in this answer without deciding what an independently enforceable note would establish. -/
namespace Talmud.HunasCorroboratedDeathbedAdmission
open Catalog

def paragraph1 : List String := ["הכא", "נמי", "אדם", "עשוי", "שלא", "להשביע", "את", "עצמו"]
def paragraph2 : List String := ["כי", "קאמר", "רב", "הונא", "התם", "דנקיט", "שטרא"]

def words : List String := paragraph1 ++ paragraph2
abbrev speaker := «rav-huna»
abbrev supported (admission deed : Bool) := admission && deed

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 10).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 2).take 6 = ["אדם", "עשוי", "שלא", "להשביע", "את", "עצמו"] ∧
     (words.drop 8).take 7 = ["כי", "קאמר", "רב", "הונא", "התם", "דנקיט", "שטרא"]) ∧
    (speaker = «rav-huna» ∧ supported true false = false ∧ supported true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 13).take 2 = ["דנקיט", "שטרא"]) ∧
    (supported a true ≠ supported a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HunasCorroboratedDeathbedAdmission
