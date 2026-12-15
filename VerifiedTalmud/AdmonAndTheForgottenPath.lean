import VerifiedTalmud.Catalog
/-! 37b:22. Assume a path certainly existed but its location cannot be proved. Compare two possible routes by length. Restrict to the owner without evidence and without a new purchase. No price ceiling is inferred. -/
namespace Talmud.AdmonAndTheForgottenPath
open Catalog

def words : List String := ["לימא", "בפלוגתא", "דאדמון", "ורבנן", "קמיפלגי", "דתנן", "מי", "שהלך", "למדינת", "הים", "ואבדה", "לו", "דרך", "שדהו", "אדמון", "אמר", "ילך", "בקצרה", "וחכ\"א", "יקח", "לו", "דרך", "במאה", "מנה", "או", "יפרח", "באויר"]

abbrev unpurchased (admon : Bool) (length other : Nat) := admon = true ∧ length ≤ other

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 14).take 2 = ["אדמון", "אמר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «admon» = true ∧
     (words.drop 10).take 8 = ["ואבדה", "לו", "דרך", "שדהו", "אדמון", "אמר", "ילך", "בקצרה"]) ∧
    (unpurchased true a b ∨ unpurchased true b a) := by
  refine ⟨by decide, ?_⟩
  simp [unpurchased]; omega

theorem consequence (a b : Nat) :
    (inPassage «admon» = true ∧
     (words.drop 18).take 9 = ["וחכ\"א", "יקח", "לו", "דרך", "במאה", "מנה", "או", "יפרח", "באויר"]) ∧
    (¬ unpurchased false a b ∧ ¬ unpurchased false b a) := by
  refine ⟨by decide, ?_⟩
  simp [unpurchased]

end Talmud.AdmonAndTheForgottenPath
