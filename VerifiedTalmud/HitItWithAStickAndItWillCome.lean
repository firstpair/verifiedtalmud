import VerifiedTalmud.Catalog
/-! 99a:5. The first flag says the borrower told the lender to hit the cow with a stick so it would come by itself, the second that it died on the way. In Rav’s revised explanation, only that instruction makes the borrower liable. Rav does not say the case is like one where the borrower gave that instruction; he says it is one where he did. With the instruction the borrower is liable; without it he is not. -/
namespace Talmud.HitItWithAStickAndItWillCome
open Catalog

def words : List String := ["אמר", "לך", "רב", "לא", "תימא", "נעשה", "כאמר", "ליה", "אלא", "אימא", "באמר", "ליה", "הכישה", "במקל", "והיא", "תבא"]

abbrev borrowerLiable (saidHit diedOnWay : Bool) : Bool := saidHit && diedOnWay

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 12).take 4 = ["הכישה", "במקל", "והיא", "תבא"]) ∧
    (borrowerLiable s d = true ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 8 = ["אמר", "לך", "רב", "לא", "תימא", "נעשה", "כאמר", "ליה"]) ∧
    (borrowerLiable true true = true ∧ borrowerLiable false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HitItWithAStickAndItWillCome
