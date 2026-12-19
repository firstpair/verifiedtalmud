import VerifiedTalmud.Catalog
/-! 112a:7. Compare the baraita’s initial formulation with its correction for minors. Being fed during the father’s lifetime remains distinct from consuming a theft left behind. Rav Pappa substitutes the case where the food itself remains. Model the common duty to restore it, leaving separate adult liability for damage outside this comparison. -/
namespace Talmud.StolenFoodRemainingWithChildren
open Catalog

def words : List String := ["תניא", "אידך", "הגוזל", "ומאכיל", "בניו", "פטורין", "מלשלם", "הניח", "לפניהם", "ואכלום", "בין", "גדולים", "בין", "קטנים", "חייבין", "קטנים", "מי", "מיחייבי", "לא", "יהא", "אלא", "דאזיק", "אזוקי", "א\"ר", "פפא", "הכי", "קאמר", "הניח", "לפניהם", "ועדיין", "לא", "אכלום", "בין", "גדולים", "בין", "קטנים", "חייבין"]

inductive State where
  | fed | inheritedEaten | inheritedIntact
  deriving DecidableEq
def stated : State → Bool
  | .fed => false
  | _ => true
def mustRestore : State → Bool
  | .inheritedIntact => true
  | _ => false

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 23).take 2 = ["א\"ר", "פפא"]) else
  false

theorem textualCase (s : State) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 5 = ["הגוזל", "ומאכיל", "בניו", "פטורין", "מלשלם"] ∧
     (words.drop 7).take 3 = ["הניח", "לפניהם", "ואכלום"] ∧
     (words.drop 15).take 3 = ["קטנים", "מי", "מיחייבי"]) ∧
    (stated s ≠ mustRestore s ↔ s = .inheritedEaten) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : State) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 27).take 5 = ["הניח", "לפניהם", "ועדיין", "לא", "אכלום"] ∧
     (words.drop 32).take 5 = ["בין", "גדולים", "בין", "קטנים", "חייבין"]) ∧
    (mustRestore s = true ↔ s = .inheritedIntact) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StolenFoodRemainingWithChildren
