import VerifiedTalmud.Catalog
/-! 95b:12. For a gain of twelve units per block calculate the three alternative shares attributed to Rabbi Shimon, without combining them. Assume a uniform price and exact divisibility. Taking one third in kind and valuing it gives the same amount as taking one third of the value. This does not decide which form is owed. -/
namespace Talmud.AshiImprovementFractions
open Catalog

def words : List String := ["אמר", "רב", "אשי", "כי", "הוינן", "בי", "רב", "כהנא", "איבעיא", "לן", "לר'", "שמעון", "דאמר", "למחצה", "לשליש", "ולרביע", "הוא", "דשקיל", "גזלן", "כי", "מסלקינן", "ליה", "בדמי", "מסלקינן", "ליה", "או", "דילמא", "מבשרא", "שקול"]

def shares (n : Nat) := (6*n,4*n,3*n)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 1 = ["שמעון"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "אשי"] ∧
     (words.drop 13).take 3 = ["למחצה", "לשליש", "ולרביע"]) ∧
    (2*(shares n).1 = 12*n ∧ 3*(shares n).2.1 = 12*n ∧ 4*(shares n).2.2 = 12*n) := by
  refine ⟨by decide, ?_⟩
  simp [shares] <;> omega

theorem consequence (n price : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 7 = ["בדמי", "מסלקינן", "ליה", "או", "דילמא", "מבשרא", "שקול"]) ∧
    ((shares n).2.1 * price = (shares (n*price)).2.1) := by
  refine ⟨by decide, ?_⟩
  simp [shares, Nat.mul_assoc]

end Talmud.AshiImprovementFractions
