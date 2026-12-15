import VerifiedTalmud.Catalog
/-! 8a:30. Count the minimum pattern separately for each communal portion. This count alone does not establish synchronization. Aggregate necessary counts only. Satisfying both minima with this budget fixes both totals. -/
namespace Talmud.TwoReadingsAndOneTranslationPerPortion
open Catalog

def words : List String := ["אמר", "רב", "הונא", "בר", "יהודה", "אמר", "רבי", "אמי", "לעולם", "ישלים", "אדם", "פרשיותיו", "עם", "הצבור", "שנים", "מקרא", "ואחד", "תרגום"]

abbrev readings (portions : Nat) := 2 * portions
abbrev translations (portions : Nat) := portions

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 6).take 2 = ["רבי", "אמי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 9).take 9 = ["ישלים", "אדם", "פרשיותיו", "עם", "הצבור", "שנים", "מקרא", "ואחד", "תרגום"]) ∧
    (readings n + translations n = 3*n) := by
  refine ⟨by decide, ?_⟩
  unfold readings translations; omega

theorem consequence (r t n : Nat) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 14).take 4 = ["שנים", "מקרא", "ואחד", "תרגום"]) ∧
    (r+t = 3*n → readings n ≤ r → translations n ≤ t → r = 2*n ∧ t = n) := by
  refine ⟨by decide, ?_⟩
  unfold readings translations; omega

end Talmud.TwoReadingsAndOneTranslationPerPortion
