import VerifiedTalmud.Catalog
/-! 55b:14–15. Six things. Three and three. -/
namespace Talmud.JerichoSixPractices
open Catalog

def paragraph14 : List String := ["תרצת", "מביאין", "מוליכין", "קשיא", "דקתני", "אין", "מביאין", "וכ\"ש", "דאין", "מוליכין", "אלא", "מחוורתא", "כדשנינן", "מעיקרא:"]
def paragraph15 : List String := ["מתני׳", "ששה", "דברים", "עשו", "אנשי", "יריחו", "על", "שלשה", "מיחו", "בידם", "ועל", "שלשה", "לא", "מיחו", "בידם", "ואלו", "הן", "שלא", "מיחו", "בידם", "מרכיבין", "דקלים", "כל", "היום", "וכורכין", "את", "שמע", "וקוצרין", "וגודשין", "לפני", "העומר", "ואלו", "שמיחו", "בידם", "מתירין", "גמזיות", "של", "הקדש"]

def words : List String := paragraph14 ++ paragraph15
abbrev practices4908 : Nat := 6

theorem textualCase  :
    ((words.drop 15).take 5 = ["ששה", "דברים", "עשו", "אנשי", "יריחו"]) ∧
    (practices4908 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 9 = ["על", "שלשה", "מיחו", "בידם", "ועל", "שלשה", "לא", "מיחו", "בידם"]) ∧
    (practices4908 = 3 + 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JerichoSixPractices
