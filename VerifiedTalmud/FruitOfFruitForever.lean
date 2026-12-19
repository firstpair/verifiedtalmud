import VerifiedTalmud.Catalog
/-! 83b:10–11. Both. Asked. -/
namespace Talmud.FruitOfFruitForever
open Catalog

def paragraph10 : List String := ["ואם", "תמצי", "לומר", "תרוייהו", "דוקא", "תרתי", "למה", "לי", "צריכא", "דאי", "כתב", "לה", "פירי", "פירות", "ולא", "כתב", "לה", "עד", "עולם", "הוה", "אמינא", "פירי", "פירות", "הוא", "דלא", "אכיל", "אבל", "פירא", "דפירי", "פירות", "אכיל", "להכי", "איצטריך", "עד", "עולם", "ואי", "כתב", "לה", "עד", "עולם", "ולא", "כתב", "לה", "פירי", "פירות", "הוה", "אמינא", "לעולם", "אפירות", "קאי", "להכי", "איצטריך", "פירי", "פירות:"]
def paragraph11 : List String := ["איבעיא", "להו", "כתב", "לה", "דין", "ודברים", "אין", "לי", "בנכסייך", "ובפירי", "פירות", "מהו", "שיאכל", "פירות", "מפירי", "פירות", "סליק", "נפשיה", "מפירי", "לא", "סליק", "נפשיה", "או", "דלמא", "מכל", "מילי", "סליק", "נפשיה"]

def words : List String := paragraph10 ++ paragraph11
abbrev needed4894 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 1 = ["צריכא"]) ∧
    (needed4894 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 65).take 5 = ["מהו", "שיאכל", "פירות", "מפירי", "פירות"]) ∧
    (needed4894 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FruitOfFruitForever
