import VerifiedTalmud.Catalog
/-! 91b:7–8. The aligned account supplies a purchase price of five hundred and cancellation of a thousand. Avira selects the price. The unnumbered Ravina selects the debt. Calculate the difference between the two bases when the forgiven sum exceeds the price by an arbitrary increment. This generalizes the arithmetic alone. -/
namespace Talmud.AvirasFiveHundredDinarAuthorization
open Catalog

def paragraph7 : List String := ["וטירפא", "בכמה", "כתבינן"]
def paragraph8 : List String := ["רבינא", "אמר", "באלפא", "רב", "עוירא", "אמר", "בחמש", "מאה", "והלכתא", "בחמש", "מאה"]

def words : List String := paragraph7 ++ paragraph8
abbrev authorization (priceBasis : Bool) (paid forgivenDebt : Nat) := if priceBasis then paid else forgivenDebt

def inPassage (p : Person) : Bool :=
  if p = «rav-avira» then decide ((words.drop 6).take 2 = ["רב", "עוירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-avira» = true ∧
     (words.drop 0).take 3 = ["וטירפא", "בכמה", "כתבינן"] ∧
     (words.drop 3).take 8 = ["רבינא", "אמר", "באלפא", "רב", "עוירא", "אמר", "בחמש", "מאה"]) ∧
    (authorization false 500 1000 = 2 * authorization true 500 1000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p k : Nat) :
    (inPassage «rav-avira» = true ∧
     (words.drop 11).take 3 = ["והלכתא", "בחמש", "מאה"]) ∧
    (authorization false p (p+k) - authorization true p (p+k) = k) := by
  refine ⟨by decide, ?_⟩
  simp [authorization]

end Talmud.AvirasFiveHundredDinarAuthorization
