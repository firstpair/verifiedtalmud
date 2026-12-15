import VerifiedTalmud.Catalog
/-! 11a:8–9. Hold the material fixed as blood entering the Sanctuary. True identifies a sin offering. Compare the two exclusions only. The second distinguishes flesh from blood within the sin offering. -/
namespace Talmud.TwoRestrictionsFromItsBlood
open Catalog

def paragraph8 : List String := ["אלא", "היינו", "טעמייהו", "דרבנן", "דאמר", "קרא", "דמה", "דמה", "של", "זו", "ולא", "דמה", "של", "אחר"]
def paragraph9 : List String := ["ואידך", "דמה", "ולא", "בשרה"]

def words : List String := paragraph8 ++ paragraph9
abbrev excludedOffering (sin : Bool) := !sin
abbrev excludedMaterial (blood : Bool) := !blood

theorem textualCase (s : Bool) :
    ((words.drop 7).take 7 = ["דמה", "של", "זו", "ולא", "דמה", "של", "אחר"]) ∧
    (excludedOffering s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    ((words.drop 14).take 4 = ["ואידך", "דמה", "ולא", "בשרה"]) ∧
    (excludedMaterial b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoRestrictionsFromItsBlood
