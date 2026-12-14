import VerifiedTalmud.Catalog
/-! 26a:7–8. A true flag means the burnt offering was named first. The first view follows the opening declaration. Rabbi Yose says the animal dies in either order. Agreement is reached exactly when the sin offering was named first. -/
namespace Talmud.HalfBurntHalfSinOffering
open Catalog

def paragraph7 : List String := ["תניא", "אידך", "בהמה", "חציה", "עולה", "וחציה", "חטאת", "(כולה)", "תיקרב", "עולה", "דברי", "ר\"מ"]
def paragraph8 : List String := ["ר'", "יוסי", "אומר", "תמות", "ושוין", "באומר", "חציה", "חטאת", "וחציה", "עולה", "שתמות"]

def words : List String := paragraph7 ++ paragraph8
abbrev offeredFirst (burntFirst : Bool) := burntFirst
abbrev offeredYose (_burntFirst : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 1 = ["יוסי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 5 = ["בהמה", "חציה", "עולה", "וחציה", "חטאת"]) ∧
    (offeredFirst o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 7 = ["ושוין", "באומר", "חציה", "חטאת", "וחציה", "עולה", "שתמות"]) ∧
    (offeredFirst o = offeredYose o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.HalfBurntHalfSinOffering
