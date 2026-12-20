import VerifiedTalmud.Catalog
/-! 38a:3, 38a:4, 38a:7–8. Use an estate of two equal positive units. If the claimant is the deceased son’s child he asks for one unit, otherwise he gets nothing against his living father. The surviving son receives at least one on either account. Use the common lower bounds as a diagnostic before applying the rule of the passage. The disputed half cannot be extracted by the uncertain claimant from the certain one here. Treat an even amount of disputed property as divisible into matching shares, whether the entire estate in the final cases or the remaining sixth in the preceding example. -/
namespace Talmud.CertainAndContestedInheritance
open Catalog

def paragraph3 : List String := ["ספק", "ויבם", "שבאו", "לחלוק", "בנכסי", "סבא", "ספק", "אמר", "האי", "גברא", "בר", "מיתנא", "הוא", "ופלגא", "דידי", "הוא", "יבם", "אמר", "את", "בראי", "דידי", "את", "ולית", "לך", "ולא", "מידי"]
def paragraph4 : List String := ["הוי", "יבם", "ודאי", "וספק", "ספק", "ואין", "ספק", "מוציא", "מידי", "ודאי"]
def paragraph7 : List String := ["סבא", "ויבם", "בנכסי", "ספק", "או", "סבא", "וספק", "בנכסי", "יבם"]
def paragraph8 : List String := ["הוי", "ממון", "המוטל", "בספק", "וחולקין:"]
def context38ap6 : List String := ["פלגא", "דקמודי", "להו", "שקלי", "תילתא", "דקא", "מודו", "ליה", "שקל", "פש", "להו", "דנקא", "הוי", "ממון", "המוטל", "בספק", "וחולקין"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph7 ++ paragraph8

def certain (first second : Nat) := min first second
def splitAmount (n : Nat) := n / 2

theorem twoPedigrees (u : Nat) :
    ((words.drop 6).take 10 = ["ספק", "אמר", "האי", "גברא", "בר", "מיתנא", "הוא", "ופלגא", "דידי", "הוא"]) ∧
    (0 < u → certain u 0 = 0 ∧ certain u (u+u) = u ∧ 0 < certain u (u+u)) := by
  refine ⟨by decide, ?_⟩
  unfold certain
  omega

theorem priorityOfCertainty (u : Nat) :
    ((words.drop 31).take 5 = ["ואין", "ספק", "מוציא", "מידי", "ודאי"]) ∧
    (2*u - (certain u 0 + certain u (u+u)) = u) := by
  refine ⟨by decide, ?_⟩
  unfold certain
  omega

theorem divisionWhereBothUncertain (n : Nat) :
    ((context38ap6.drop 9).take 8 = ["פש", "להו", "דנקא", "הוי", "ממון", "המוטל", "בספק", "וחולקין"] ∧
     (words.drop 36).take 4 = ["סבא", "ויבם", "בנכסי", "ספק"] ∧
     (words.drop 45).take 5 = ["הוי", "ממון", "המוטל", "בספק", "וחולקין:"]) ∧
    (splitAmount (2*n) = n ∧ 12*n - (6*n + 4*n) = 2*splitAmount (2*n)) := by
  refine ⟨by decide, ?_⟩
  unfold splitAmount
  omega

end Talmud.CertainAndContestedInheritance
