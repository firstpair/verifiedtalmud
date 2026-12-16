import VerifiedTalmud.Catalog
/-! 5a:20. The issue continues on 5b. For one challenged set the two readings of Rabbi Yehuda count the same one set. The wording singles out the first of many. Rava’s proposed reading counts none in a multiple-set case. The Gemara questions this reading. -/
namespace Talmud.OneSetOrTheFirstOfMany
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "איסטטית", "היא", "זו", "כו':"]

abbrev sets288 (n : Nat) := (min n 1, if n = 1 then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["רבי", "יהודה", "אומר", "איסטטית", "היא", "זו"]) ∧
    (sets288 1 = (1,1)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 3 = ["איסטטית", "היא", "זו"]) ∧
    (2 ≤ n → sets288 n = (1,0)) := by
  refine ⟨by decide, ?_⟩
  intro h; unfold sets288; split <;> simp <;> omega

end Talmud.OneSetOrTheFirstOfMany
