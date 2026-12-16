import VerifiedTalmud.Catalog
/-! 67b:1. Rabba bar Rav Huna’s report starts on 67a. Some false is a negative ruling, while none records the absence of a determination for two. For the three positive counts under comparison only two lack an answer in the first report. Rabbi Yoḥanan excludes every count above one. -/
namespace Talmud.TheUnresolvedKnotOfTwoHairs
open Catalog

def words : List String := ["שלש", "אינן", "חוצצות", "שתים", "איני", "יודע", "ור'", "יוחנן", "אמר", "אנו", "אין", "לנו", "אלא", "אחת"]

abbrev report767 (n : Nat) : Option Bool := if n = 1 then some true else if n = 3 then some false else none
abbrev tradition767 (n : Nat) := decide (n = 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 6 = ["שלש", "אינן", "חוצצות", "שתים", "איני", "יודע"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["שלש", "אינן", "חוצצות", "שתים", "איני", "יודע"]) ∧
    (report767 1 = some true ∧ report767 2 = none ∧ report767 3 = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 8 = ["ור'", "יוחנן", "אמר", "אנו", "אין", "לנו", "אלא", "אחת"]) ∧
    (1 ≤ n → n ≤ 3 → (report767 n ≠ some (tradition767 n) ↔ n = 2)) := by
  refine ⟨by decide, ?_⟩
  intro a b
  have h : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with h | h | h <;> subst n <;> decide

end Talmud.TheUnresolvedKnotOfTwoHairs
