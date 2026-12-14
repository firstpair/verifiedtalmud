import VerifiedTalmud.Catalog
/-! 28a:3. The flags record a regular sleep and a brief nap. He slept in the study hall in neither way. The first flag says he heard the matter from his teacher, the second that he said it. He never said anything not heard from his teacher. The paragraph does not name the speaker, so no one is named. -/
namespace Talmud.NeverSaidWhatHeDidNotHear
open Catalog

def words : List String := ["אמרו", "לו", "כל", "דבריך", "אינן", "אלא", "מפי", "השמועה", "אמר", "להם", "הזקקתוני", "לומר", "דבר", "שלא", "שמעתי", "מפי", "רבותי", "מימי", "לא", "קדמני", "אדם", "בבית", "המדרש", "ולא", "ישנתי", "בבית", "המדרש", "לא", "שינת", "קבע", "ולא", "שינת", "עראי", "ולא", "הנחתי", "אדם", "בבית", "המדרש", "ויצאתי", "ולא", "שחתי", "שיחת", "חולין", "ולא", "אמרתי", "דבר", "שלא", "שמעתי", "מפי", "רבי", "מעולם"]

abbrev sleptInHall (fixedSleep nap : Bool) := fixedSleep || nap
abbrev saidOnlyHeard (heardFromTeacher said : Bool) := !said || heardFromTeacher

theorem textualCase (f n : Bool) :
    ((words.drop 23).take 10 = ["ולא", "ישנתי", "בבית", "המדרש", "לא", "שינת", "קבע", "ולא", "שינת", "עראי"]) ∧
    (sleptInHall f n = false ↔ f = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem consequence (h s : Bool) :
    ((words.drop 43).take 8 = ["ולא", "אמרתי", "דבר", "שלא", "שמעתי", "מפי", "רבי", "מעולם"]) ∧
    (saidOnlyHeard h s = false ↔ s = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.NeverSaidWhatHeDidNotHear
