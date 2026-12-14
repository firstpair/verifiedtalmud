import VerifiedTalmud.Catalog
/-! 18b:17–18. The first flag marks a claimant who says the document has a hole, the second one who places it beside a named letter. Rav Ashi returns the bill only on that precise mark. A hole mentioned without its place is not a decisive mark, so the bill is not returned; with the letter named it is. -/
namespace Talmud.HoleBesideSuchALetter
open Catalog

def paragraph17 : List String := ["רב", "אשי", "אמר", "כגון", "דקא", "אמר", "נקב", "יש", "בו", "בצד", "אות", "פלונית"]
def paragraph18 : List String := ["ודוקא", "בצד", "אות", "פלונית", "אבל", "נקב", "בעלמא", "לא"]

def words : List String := paragraph17 ++ paragraph18
abbrev returned (hole nextToLetter : Bool) := hole && nextToLetter

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (h l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 6 = ["נקב", "יש", "בו", "בצד", "אות", "פלונית"]) ∧
    (returned h l = true ↔ h = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (h l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 16).take 4 = ["אבל", "נקב", "בעלמא", "לא"]) ∧
    (returned true false = false ∧ (returned h l = false ↔ h = false ∨ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

end Talmud.HoleBesideSuchALetter
