import VerifiedTalmud.Catalog
/-! 5b:17. One as a sin offering and one as a burnt offering, as the verse says “make one a sin offering and the other a burnt offering”. The flags mark a sin offering and its comparison to the burnt offering by “second”: like the burnt offering, it was not eaten. Rabbi Shimon, written ר"ש, is not linked. -/
namespace Talmud.SecondBullOfTheLevites
open Catalog

def words : List String := ["תניא", "ר\"ש", "אומר", "מה", "תלמוד", "לומר", "ופר", "שני", "בן", "בקר", "תקח", "לחטאת", "אם", "ללמד", "שהם", "שנים", "והלא", "כבר", "נאמר", "ועשה", "את", "האחד", "חטאת", "ואת", "האחד", "עולה", "לה'", "[אלא]", "יכול", "[תהא]", "נאכלת", "חטאת", "ללוים", "ת\"ל", "ופר", "שני", "שני", "לעולה", "מה", "עולה", "לא", "נאכלת"]

abbrev bulls (sinOffering burntOffering : Nat) : Nat := sinOffering + burntOffering
abbrev eaten (sinOffering likeBurnt : Bool) := sinOffering && !likeBurnt

theorem textualCase (n : Nat) :
    ((words.drop 6).take 6 = ["ופר", "שני", "בן", "בקר", "תקח", "לחטאת"]) ∧
    (bulls 1 1 = 2 ∧ bulls n 0 = n) := by
  refine ⟨by decide, ?_⟩
  unfold bulls
  omega

theorem consequence (s : Bool) :
    ((words.drop 38).take 4 = ["מה", "עולה", "לא", "נאכלת"]) ∧
    (eaten s true = false ∧ eaten true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecondBullOfTheLevites
