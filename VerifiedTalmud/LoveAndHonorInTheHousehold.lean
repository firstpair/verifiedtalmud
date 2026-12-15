import VerifiedTalmud.Catalog
/-! 62b:19. Use ranks merely to encode the comparison with self. The first is equality and the second is strict. Hold the first pair fixed. Track guidance and the stated timing together as features of the passage, without claiming a causal law. -/
namespace Talmud.LoveAndHonorInTheHousehold
open Catalog

def words : List String := ["ת\"ר", "האוהב", "את", "אשתו", "כגופו", "והמכבדה", "יותר", "מגופו", "והמדריך", "בניו", "ובנותיו", "בדרך", "ישרה", "והמשיאן", "סמוך", "לפירקן", "עליו", "הכתוב", "אומר", "וידעת", "כי", "שלום", "אהלך", "האוהב", "את", "שכיניו", "והמקרב", "את", "קרוביו", "והנושא", "את", "בת", "אחותו"]

abbrev comparisons (self love honor : Nat) := love = self ∧ self < honor
abbrev family (guide timing : Bool) := guide && timing

theorem textualCase (s l h : Nat) :
    ((words.drop 1).take 7 = ["האוהב", "את", "אשתו", "כגופו", "והמכבדה", "יותר", "מגופו"]) ∧
    (comparisons s l h → l < h ∧ ¬ comparisons s h l) := by
  refine ⟨by decide, ?_⟩
  unfold comparisons; omega

theorem consequence (g t : Bool) :
    ((words.drop 8).take 5 = ["והמדריך", "בניו", "ובנותיו", "בדרך", "ישרה"] ∧
     (words.drop 13).take 3 = ["והמשיאן", "סמוך", "לפירקן"] ∧
     (words.drop 19).take 4 = ["וידעת", "כי", "שלום", "אהלך"]) ∧
    (family g t = true ↔ g = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases t <;> decide

end Talmud.LoveAndHonorInTheHousehold
