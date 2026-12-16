import VerifiedTalmud.Catalog
/-! 28b:1. The baraita allows a slave to have read on his own. Reading three verses alone need not establish either release or the treatment given a child. For this comparison hold reading fixed and vary the household’s action in sending the child for instruction. This models a distinction in evidence, without inferring lineage from literacy alone. -/
namespace Talmud.IndependentReadingAndSchoolAttendance
open Catalog

def words : List String := ["אפוטרופוס", "או", "שהניח", "תפילין", "בפני", "רבו", "או", "שקרא", "שלשה", "פסוקים", "בבית", "הכנסת", "הרי", "זה", "לא", "יצא", "לחירות", "התם", "דאיקרי", "עבד", "מדעתו", "כי", "קאמרינן", "דקא", "נהיג", "ביה", "מנהג", "בנים:"]

abbrev evidence172 (reads sentAsChild : Bool) := reads && sentAsChild

theorem textualCase (r : Bool) :
    ((words.drop 7).take 10 = ["שקרא", "שלשה", "פסוקים", "בבית", "הכנסת", "הרי", "זה", "לא", "יצא", "לחירות"] ∧
     (words.drop 17).take 4 = ["התם", "דאיקרי", "עבד", "מדעתו"]) ∧
    (evidence172 r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 21).take 7 = ["כי", "קאמרינן", "דקא", "נהיג", "ביה", "מנהג", "בנים:"]) ∧
    (evidence172 r true ≠ evidence172 r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.IndependentReadingAndSchoolAttendance
