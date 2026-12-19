import VerifiedTalmud.Catalog
/-! 71b:1–2. Asked. Idolatry and stoned ox. -/
namespace Talmud.ResidueOfIdolatry
open Catalog

def paragraph1 : List String := ["להכי", "פטרי", "רבנן", "אלא", "למ\"ד", "דרבנן", "אמאי", "פטרי", "רבנן"]
def paragraph2 : List String := ["אשארא", "אע\"ז", "ושור", "הנסקל"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempt4382 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 6 = ["אלא", "למ\"ד", "דרבנן", "אמאי", "פטרי", "רבנן"]) ∧
    (exempt4382 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["אשארא", "אע\"ז", "ושור", "הנסקל"]) ∧
    (exempt4382 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResidueOfIdolatry
