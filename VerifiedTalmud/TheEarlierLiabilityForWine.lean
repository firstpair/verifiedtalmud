import VerifiedTalmud.Catalog
/-! 53a:6–7. Track only the objection based on simultaneous greater liability. Neither of the first two cases has that competing liability. Use Rabbi Yirmeya’s timing as explained by the aligned edition. Liability at lifting precedes the other liability, defeating this particular objection. -/
namespace Talmud.TheEarlierLiabilityForWine
open Catalog

def paragraph6 : List String := ["ואי", "אשמעינן", "מטמא", "ומדמע", "משום", "דלא", "קים", "ליה", "בדרבה", "מיניה"]
def paragraph7 : List String := ["אבל", "מנסך", "דקים", "ליה", "בדרבה", "מיניה", "אימא", "לא", "קא", "משמע", "לן", "כדרבי", "ירמיה"]

def words : List String := paragraph6 ++ paragraph7
abbrev displaced (greater : Bool) (civil other : Nat) := greater = true ∧ civil = other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 21).take 2 = ["כדרבי", "ירמיה"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 2).take 8 = ["מטמא", "ומדמע", "משום", "דלא", "קים", "ליה", "בדרבה", "מיניה"]) ∧
    (¬ displaced false t t ∧ displaced true t t) := by
  refine ⟨by decide, ?_⟩
  simp [displaced]

theorem consequence (lift pour : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 10).take 8 = ["אבל", "מנסך", "דקים", "ליה", "בדרבה", "מיניה", "אימא", "לא"] ∧
     (words.drop 18).take 5 = ["קא", "משמע", "לן", "כדרבי", "ירמיה"]) ∧
    (lift < pour → ¬ displaced true lift pour) := by
  refine ⟨by decide, ?_⟩
  simp [displaced]; omega

end Talmud.TheEarlierLiabilityForWine
