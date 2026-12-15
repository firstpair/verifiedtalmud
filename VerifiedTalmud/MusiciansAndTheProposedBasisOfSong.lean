import VerifiedTalmud.Catalog
/-! 11a:2. Restrict the comparison to the two named positions in the suggestion. Vocal primacy still allows accompaniment. The pairing is introduced as a question. The result tests that pairing without endorsing it as the final explanation. -/
namespace Talmud.MusiciansAndTheProposedBasisOfSong
open Catalog

def words : List String := ["ועבדי", "כהנים", "היו", "כו':", "לימא", "בהא", "קמיפלגי", "דמ\"ד", "עבדים", "היו", "קסבר", "עיקר", "שירה", "בפה", "וכלי", "לבסומי", "קלא", "הוא", "דעבידא", "ומ\"ד", "לוים", "היו", "קסבר", "עיקר", "שירה", "בכלי"]

abbrev proposed72 (levites instrumentsPrimary : Bool) := levites = instrumentsPrimary

theorem textualCase (i : Bool) :
    ((words.drop 4).take 3 = ["לימא", "בהא", "קמיפלגי"] ∧
     (words.drop 8).take 11 = ["עבדים", "היו", "קסבר", "עיקר", "שירה", "בפה", "וכלי", "לבסומי", "קלא", "הוא", "דעבידא"]) ∧
    (proposed72 false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 19).take 7 = ["ומ\"ד", "לוים", "היו", "קסבר", "עיקר", "שירה", "בכלי"]) ∧
    (proposed72 true i ↔ ¬ proposed72 false i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.MusiciansAndTheProposedBasisOfSong
