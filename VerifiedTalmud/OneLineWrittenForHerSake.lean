import VerifiedTalmud.Catalog
/-! 5b:22. Rabba bar bar Ḥana asked Rabbi Elazar about a bill half written in his presence. The first flag marks a line written in the agent’s presence, the second that it was written for her sake. Rav Ashi’s following comment is not modeled. Rabbi Elazar requires a single line written for her sake, so any document of at least one line in which one line was witnessed qualifies. -/
namespace Talmud.OneLineWrittenForHerSake
open Catalog

def words : List String := ["רבה", "בר", "בר", "חנה", "אייתי", "גיטא", "פלגא", "איכתב", "קמיה", "ופלגא", "לא", "איכתב", "קמיה", "אתא", "לקמיה", "דרבי", "אלעזר", "אמר", "ליה", "אפילו", "לא", "כתב", "בו", "אלא", "שיטה", "אחת", "לשמה", "שוב", "אינו", "צריך", "רב", "אשי", "אמר"]

abbrev validWithoutTestimony (lineWitnessed forHerSake : Bool) := lineWitnessed && forHerSake
abbrev enoughWitnessed (witnessed total : Nat) : Prop := 1 ≤ witnessed ∧ witnessed ≤ total

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 15).take 3 = ["דרבי", "אלעזר", "אמר"]) else
  if p = «rav-ashi» then decide ((words.drop 30).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 11 = ["אפילו", "לא", "כתב", "בו", "אלא", "שיטה", "אחת", "לשמה", "שוב", "אינו", "צריך"]) ∧
    (validWithoutTestimony true true = true ∧ validWithoutTestimony false s = false ∧ validWithoutTestimony l false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (t : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 7 = ["פלגא", "איכתב", "קמיה", "ופלגא", "לא", "איכתב", "קמיה"]) ∧
    (1 ≤ t → enoughWitnessed 1 t) := by
  refine ⟨by decide, ?_⟩
  unfold enoughWitnessed
  omega

end Talmud.OneLineWrittenForHerSake
