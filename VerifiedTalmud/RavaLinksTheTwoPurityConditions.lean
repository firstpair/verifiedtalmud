import VerifiedTalmud.Catalog
/-! 79a:19–20. Rava links application of the meat prohibition to application of the purity requirement for the eater. False means that the corresponding restriction is suspended. Combine the positive and negative cases of the exposition. The flags describe applicability of rules, without asserting that meat and eater have identical purity status. -/
namespace Talmud.RavaLinksTheTwoPurityConditions
open Catalog

def paragraph19 : List String := ["ורבא", "אמר", "אפילו", "טמאין", "נמי", "עבדי", "מאי", "טעמא", "דכתיב", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "באש", "ישרף", "והבשר", "כל", "טהור", "יאכל", "בשר"]
def paragraph20 : List String := ["כל", "היכא", "דלא", "קרינן", "ביה", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "לא", "קרינן", "ביה", "והבשר", "כל", "טהור", "יאכל", "בשר", "כל", "היכא", "דקרינן", "ביה", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "קרינן", "ביה", "והבשר", "כל", "טהור", "יאכל", "בשר"]

def words : List String := paragraph19 ++ paragraph20
abbrev clauses1393 (meat eater : Bool) := (meat || !eater) && (!meat || eater)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ורבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["אפילו", "טמאין", "נמי", "עבדי"] ∧
     (words.drop 26).take 20 = ["כל", "היכא", "דלא", "קרינן", "ביה", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "לא", "קרינן", "ביה", "והבשר", "כל", "טהור", "יאכל", "בשר"]) ∧
    (clauses1393 false e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 46).take 18 = ["כל", "היכא", "דקרינן", "ביה", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "קרינן", "ביה", "והבשר", "כל", "טהור", "יאכל", "בשר"]) ∧
    (clauses1393 m e = true ↔ m = e) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.RavaLinksTheTwoPurityConditions
