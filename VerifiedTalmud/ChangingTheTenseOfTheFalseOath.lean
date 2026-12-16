import VerifiedTalmud.Catalog
/-! 21a:3. The vain oath denies something publicly known. The proposed textual correction concerns only the other category. The initial reading contradicts the past. The revised wording places the inconsistent conduct after the oath. -/
namespace Talmud.ChangingTheTenseOfTheFalseOath
open Catalog

def words : List String := ["מיתיבי", "אי", "זו", "היא", "שבועת", "שוא", "נשבע", "לשנות", "את", "הידוע", "לאדם", "שבועת", "שקר", "נשבע", "להחליף", "אימא", "נשבע", "ומחליף"]

abbrev oaths480 (emended : Bool) := ("denial of known fact",if emended then "later breach" else "past contradiction")

theorem textualCase (e : Bool) :
    ((words.drop 1).take 10 = ["אי", "זו", "היא", "שבועת", "שוא", "נשבע", "לשנות", "את", "הידוע", "לאדם"]) ∧
    ((oaths480 e).1 = "denial of known fact") := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 11).take 7 = ["שבועת", "שקר", "נשבע", "להחליף", "אימא", "נשבע", "ומחליף"]) ∧
    ((oaths480 false).2 = "past contradiction" ∧ (oaths480 true).2 = "later breach") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChangingTheTenseOfTheFalseOath
