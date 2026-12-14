import VerifiedTalmud.Catalog
/-! 2b:26. Model two disjoint sets of independently chargeable categories. Count categories, not repeated instances within a category. The passage gives alternative attributions. Combining nonempty groups preserves the separate tally but loses one of the two collective counts. -/
namespace Talmud.SeparateCountsAnalogy
open Catalog

def words : List String := ["א\"ר", "יונה", "ואיתימא", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "קרא", "כי", "כל", "אשר", "יעשה", "מכל", "התועבות", "וגו'", "הואיל", "וכך", "הקיש", "הוא", "הוקשו", "כל", "העריות", "כולן", "לאחותו", "מה", "אחותו", "חייבין", "עליה", "בפני", "עצמה", "אף", "כל", "חייבין", "עליה", "בפני", "עצמה"]

def separately (a b : Nat) := a+b
def grouped (a b : Nat) := if a+b = 0 then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 1).take 1 = ["יונה"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 4).take 1 = ["הונא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 26).take 6 = ["מה", "אחותו", "חייבין", "עליה", "בפני", "עצמה"] ∧
     (words.drop 32).take 6 = ["אף", "כל", "חייבין", "עליה", "בפני", "עצמה"]) ∧
    (grouped a b < separately a b ↔ 2 ≤ a+b) := by
  refine ⟨by decide, ?_⟩
  unfold grouped separately
  split <;> omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 21).take 5 = ["הוקשו", "כל", "העריות", "כולן", "לאחותו"]) ∧
    (0 < a → 0 < b → separately a b - grouped a b = (a-1)+(b-1)+1) := by
  refine ⟨by decide, ?_⟩
  unfold grouped separately
  split <;> omega

end Talmud.SeparateCountsAnalogy
