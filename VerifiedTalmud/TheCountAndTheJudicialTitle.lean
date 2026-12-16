import VerifiedTalmud.Catalog
/-! 105a:3. The tanna selects pertinent judges from three. The shorter list contains two. Selection alone leaves decrees and theft as distinct labels. The terminological objection remains. -/
namespace Talmud.TheCountAndTheJudicialTitle
open Catalog

def words : List String := ["בשלמא", "תלת", "אתרין", "לא", "קשיא", "דחשיב", "ליה", "קתני", "דלא", "חשיב", "ליה", "לא", "קתני", "אלא", "גזירות", "אגזילות", "קשיא"]

abbrev listing670 (omitted : Nat) (title : String) := (3-omitted,title)

theorem textualCase (n : Nat) :
    ((words.drop 0).take 13 = ["בשלמא", "תלת", "אתרין", "לא", "קשיא", "דחשיב", "ליה", "קתני", "דלא", "חשיב", "ליה", "לא", "קתני"]) ∧
    ((listing670 n "decrees").1 = 2 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp <;> omega

theorem consequence  :
    ((words.drop 13).take 4 = ["אלא", "גזירות", "אגזילות", "קשיא"]) ∧
    ((listing670 1 "decrees").1 = (listing670 1 "theft").1 ∧ listing670 1 "decrees" ≠ listing670 1 "theft") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheCountAndTheJudicialTitle
