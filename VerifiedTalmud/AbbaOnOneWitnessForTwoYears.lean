import VerifiedTalmud.Catalog
/-! 34a:4. The Gemara compares the case of Rabbi Abba to one witness. The witness testifies to two years of use, and the comparison is in terms of the produce. -/
namespace Talmud.AbbaOnOneWitnessForTwoYears
open Catalog

def words : List String := ["אלא", "אי", "דמיא", "הא", "דרבי", "אבא", "לחד", "סהדא", "ולתרתי", "שני", "ולפירי:"]

abbrev compares (p : Person) (witnesses years : Nat) : Bool := decide (p = «rabbi-abba») && witnesses == 1 && years == 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 4).take 2 = ["דרבי", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 2).take 6 = ["דמיא", "הא", "דרבי", "אבא", "לחד", "סהדא"]) ∧
    (compares «rabbi-abba» 1 2 = true ∧ compares «rabbi-abba» 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 8).take 3 = ["ולתרתי", "שני", "ולפירי:"]) ∧
    (compares «rabbi-abba» 1 3 = false ∧ compares «rabbi-abba» 1 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaOnOneWitnessForTwoYears
