import VerifiedTalmud.Catalog
/-! 100b:20. They divide: each takes half. For an amount divisible by two the halves restore the whole; the amount itself is a free parameter. The flag marks that the ownership of the money is in doubt. The Gemara attributes the ruling to Sumkhos, who holds that money whose ownership is uncertain is divided; when there is no doubt nothing is divided. -/
namespace Talmud.BothSayIDoNotKnowAndSumkhos
open Catalog

def words : List String := ["זה", "אומר", "איני", "יודע", "וזה", "אומר", "איני", "יודע", "יחלוקו:", "הא", "מני", "סומכוס", "היא", "דאמר", "ממון", "המוטל", "בספק", "חולקין"]

abbrev half (amount : Nat) : Nat := amount / 2
abbrev dividedBy (p : Person) (doubtful : Bool) : Bool := decide (p = «sumkhos») && doubtful

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 11).take 1 = ["סומכוס"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 0).take 8 = ["זה", "אומר", "איני", "יודע", "וזה", "אומר", "איני", "יודע"]) ∧
    (a % 2 = 0 → half a + half a = a) := by
  refine ⟨by decide, ?_⟩
  unfold half
  omega

theorem consequence (d : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 14).take 4 = ["ממון", "המוטל", "בספק", "חולקין"]) ∧
    (dividedBy «sumkhos» d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BothSayIDoNotKnowAndSumkhos
