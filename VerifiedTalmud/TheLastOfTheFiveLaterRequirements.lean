import VerifiedTalmud.Catalog
import VerifiedTalmud.StringenciesBeforeTheFinalBath
/-! 21a:1. Restrict to the stage when the remaining requirement discussed here is immersion. Either mourning or the expiation case supplies its own ground for this extra sacred-food precaution. Use the division in the following discussion and the list on the previous page. The last bath is outside the first group. Neither teruma nor otherwise ordinary food kept to that standard imports it. -/
namespace Talmud.TheLastOfTheFiveLaterRequirements
open Catalog

def words : List String := ["האונן", "ומחוסר", "כפורים", "צריכין", "טבילה", "לקדש", "אבל", "לא", "לתרומה:"]
def context21bp2 : List String := ["רבי", "אילא", "לטעמיה", "דאמר", "רבי", "אילא", "א\"ר", "חנינא", "בר", "פפא", "עשר", "מעלות", "שנו", "כאן", "חמש", "ראשונות", "בין", "לקדש", "בין", "לחולין", "שנעשו", "על", "טהרת", "הקדש", "אחרונות", "לקדש", "אבל", "לא", "לחולין", "שנעשו", "על", "טהרת", "הקדש"]


open StringenciesBeforeTheFinalBath StringenciesBeforeTheFinalBath.Caution
def required (sacred equivalent mourner atonement : Bool) :=
  acts sacred equivalent finalBath && (mourner || atonement)

theorem statuses (e m a : Bool) :
    ((words.drop 0).take 5 = ["האונן", "ומחוסר", "כפורים", "צריכין", "טבילה"]) ∧
    (required true e m a = false ↔ m = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> cases a <;> decide

theorem lastItem (e m a : Bool) :
    ((context21bp2.drop 24).take 9 = ["אחרונות", "לקדש", "אבל", "לא", "לחולין", "שנעשו", "על", "טהרת", "הקדש"] ∧
     (words.drop 5).take 4 = ["לקדש", "אבל", "לא", "לתרומה:"]) ∧
    (listed.getLast? = some finalBath ∧ required false e m a = false ∧ required true e m a = required true false m a) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> cases a <;> decide

end Talmud.TheLastOfTheFiveLaterRequirements
