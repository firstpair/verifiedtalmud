import VerifiedTalmud.Catalog
/-! 119b:10–11. The original stalk functions as a handle. The stem example invokes protection. The final words after the common causal connective name those distinct roles. Restrict the comparison to these two clauses. Sharing an attachment structure leaves their legal classifications distinct. -/
namespace Talmud.StalkAndStemWithDifferentLegalRoles
open Catalog

def paragraph10 : List String := ["כדאמר", "רב", "אחא", "בריה", "דרבא", "בקולחא", "ומשום", "יד"]
def paragraph11 : List String := ["הכא", "נמי", "בשדרה", "ומשום", "שומר"]

def words : List String := paragraph10 ++ paragraph11
abbrev role104 (stem : Bool) := if stem then paragraph11.getLast? else paragraph10.getLast?

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     (words.drop 0).take 8 = ["כדאמר", "רב", "אחא", "בריה", "דרבא", "בקולחא", "ומשום", "יד"] ∧
     (words.drop 8).take 5 = ["הכא", "נמי", "בשדרה", "ומשום", "שומר"]) ∧
    (paragraph10.reverse[1]? = paragraph11.reverse[1]? ∧ role104 false ≠ role104 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     (words.drop 5).take 3 = ["בקולחא", "ומשום", "יד"] ∧
     (words.drop 10).take 3 = ["בשדרה", "ומשום", "שומר"]) ∧
    (role104 a = role104 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StalkAndStemWithDifferentLegalRoles
