import VerifiedTalmud.Catalog
/-! 31a:11–12. The first flag marks the later ruling, the second an open barrel. At first all barrels were forbidden; later only open ones. They came to think that a Samaritan, careless about a gentile touching open barrels, does care about sealed ones, so a sealed barrel is permitted. -/
namespace Talmud.SamaritanWineOpenAndSealed
open Catalog

def paragraph11 : List String := ["ת\"ר", "בראשונה", "היו", "אומרים", "יין", "של", "עין", "כושי", "אסור", "מפני", "בירת", "סריקא", "ושל", "ברקתא", "אסור", "מפני", "כפר", "פרשאי", "ושל", "זגדור", "אסור", "מפני", "כפר", "שלים", "חזרו", "לומר", "חביות", "פתוחות", "אסורות", "סתומות", "מותרות"]
def paragraph12 : List String := ["מעיקרא", "מאי", "סבור", "ולבסוף", "מאי", "סבור", "מעיקרא", "סבור", "אין", "כותי", "מקפיד", "על", "מגע", "עובד", "כוכבים", "לא", "שנא", "פתוחות", "ולא", "שנא", "סתומות", "ולבסוף", "סבור", "כי", "לא", "קפיד", "אפתוחות", "אסתומות", "מקפיד", "קפיד"]

def words : List String := paragraph11 ++ paragraph12
abbrev wineForbidden (ultimately opened : Bool) : Bool := if ultimately then opened else true

theorem textualCase (o : Bool) :
    ((words.drop 24).take 7 = ["חזרו", "לומר", "חביות", "פתוחות", "אסורות", "סתומות", "מותרות"]) ∧
    (wineForbidden false o = true ∧ wineForbidden true true = true ∧ wineForbidden true false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    ((words.drop 58).take 3 = ["אסתומות", "מקפיד", "קפיד"]) ∧
    (wineForbidden true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SamaritanWineOpenAndSealed
