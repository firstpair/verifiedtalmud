import VerifiedTalmud.Catalog
/-! 118b:12–13. Given Rabbi Yitzḥak’s premise, direct return to the purse supports discovery. Delivery to the hand may allow mixing. Other means an unknown number of preexisting coins. Compare the two explanatory models only for purse returns. -/
namespace Talmud.TwoAccountsOfReturningCoins
open Catalog

def paragraph12 : List String := ["ואי", "בעית", "אימא", "דכ\"ע", "אית", "להו", "דר'", "יצחק", "ולא", "קשיא", "הא", "דמני", "ורמא", "ליה", "בכיסיה", "והא", "דמני", "ורמא", "לידיה"]
def paragraph13 : List String := ["ואיבעית", "אימא", "אידי", "ואידי", "דמני", "ורמא", "בכיסיה", "הא", "דאית", "ליה", "זוזי", "אחריני", "בכיסיה", "הא", "דלית", "ליה", "זוזי", "אחריני", "בכיסיה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev noticed (second purse other : Bool) := purse && !(second && other)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 2 = ["דר'", "יצחק"]) else
  false

theorem textualCase (p o : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 5 = ["דכ\"ע", "אית", "להו", "דר'", "יצחק"] ∧
     (words.drop 10).take 9 = ["הא", "דמני", "ורמא", "ליה", "בכיסיה", "והא", "דמני", "ורמא", "לידיה"]) ∧
    (noticed false p o = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 21).take 5 = ["אידי", "ואידי", "דמני", "ורמא", "בכיסיה"] ∧
     (words.drop 26).take 12 = ["הא", "דאית", "ליה", "זוזי", "אחריני", "בכיסיה", "הא", "דלית", "ליה", "זוזי", "אחריני", "בכיסיה:"]) ∧
    (noticed true true o ≠ noticed false true o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoAccountsOfReturningCoins
