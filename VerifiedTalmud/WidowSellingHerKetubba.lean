import VerifiedTalmud.Catalog
/-! 97b:10. The first flag marks a sale for her maintenance, the second a divorcée. A widow who sold part of her marriage contract sells the rest only in court, in the first tanna’s view. The first flag marks a sale for maintenance, the second a divorcée. A widow sells for her maintenance without a court, but a divorcée sells only in court. -/
namespace Talmud.WidowSellingHerKetubba
open Catalog

def words : List String := ["מתני׳", "מכרה", "כתובתה", "או", "מקצתה", "משכנה", "כתובתה", "או", "מקצתה", "נתנה", "כתובתה", "לאחר", "או", "מקצתה", "לא", "תמכור", "את", "השאר", "אלא", "בבית", "דין", "וחכ\"א", "מוכרת", "היא", "אפי'", "ארבעה", "וחמשה", "פעמים", "ומוכרת", "למזונות", "שלא", "בבית", "דין", "וכותבת", "למזונות", "מכרתי", "וגרושה", "לא", "תמכור", "אלא", "בבית", "דין:"]

abbrev needsCourt (forMaintenance divorced : Bool) : Bool := divorced || !forMaintenance

theorem textualCase (d : Bool) :
    ((words.drop 14).take 7 = ["לא", "תמכור", "את", "השאר", "אלא", "בבית", "דין"]) ∧
    (needsCourt false d = true ∧ needsCourt true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Bool) :
    ((words.drop 36).take 6 = ["וגרושה", "לא", "תמכור", "אלא", "בבית", "דין:"]) ∧
    (needsCourt m true = true ∧ needsCourt true false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WidowSellingHerKetubba
