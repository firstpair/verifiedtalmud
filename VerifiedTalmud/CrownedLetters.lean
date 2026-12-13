import VerifiedTalmud.Catalog
/-! Menachot 29b:6. SOURCE: extract Rava's seven mnemonic
letters from the checked reading. MODEL: count crowns for written
occurrences of those exact characters. No normalization of other
final forms or claims about other scribal decorations. -/
namespace Talmud.CrownedLetters
open Catalog

def mnemonic : List String := ["שעטנ\"ז", "ג\"ץ"]

def letters := (mnemonic.flatMap String.toList).filter (· != '"')

def budget (speaker : Person) (xs : List Char) :=
  if speaker=«rava» then 3 * (xs.filter (· ∈ letters)).length else 0

theorem alphabet : letters = ['ש','ע','ט','נ','ז','ג','ץ'] ∧ letters.Nodup := by decide

theorem exemplar : budget «rava» letters = 21 := by decide

theorem append (a b : List Char) :
    budget «rava» (a++b) = budget «rava» a + budget «rava» b := by
  simp [budget,List.filter_append,Nat.mul_add]

theorem marginal (l r : List Char) (c : Char) :
    budget «rava» (l ++ c::r) = budget «rava» (l++r) + (if c ∈ letters then 3 else 0) := by
  rw [append,append]
  by_cases h : c ∈ letters <;> simp [budget,h] <;> omega

theorem replace (l r : List Char) (c d : Char) :
    budget «rava» (l++c::r) = budget «rava» (l++d::r) ↔ (c ∈ letters ↔ d ∈ letters) := by
  rw [marginal,marginal]
  by_cases a : c ∈ letters <;> by_cases b : d ∈ letters <;> simp [a,b]

theorem upper (xs : List Char) : budget «rava» xs ≤ 3*xs.length := by
  simp only [budget,ite_true]
  exact Nat.mul_le_mul_left _ (List.length_filter_le _ _)

theorem permuted {a b : List Char} (h : a.Perm b) : budget «rava» a = budget «rava» b := by
  simp [budget,(h.filter (fun c => decide (c ∈ letters))).length_eq]

end Talmud.CrownedLetters
