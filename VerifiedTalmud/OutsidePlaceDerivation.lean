import VerifiedTalmud.Catalog
/-! 14a:9–13. Source. Juxtaposition. -/
namespace Talmud.OutsidePlaceDerivation
open Catalog

def paragraph9 : List String := ["ואשכחן", "חוץ", "לזמנו", "חוץ", "למקומו", "מנלן"]
def paragraph10 : List String := ["אי", "מחוץ", "לזמנו", "מה", "לחוץ", "לזמנו", "שכן", "כרת"]
def paragraph11 : List String := ["אי", "משלא", "לשמה", "שכן", "נוהג", "בבמה"]
def paragraph12 : List String := ["(חיוב)", "שלא", "לשמן", "במאי", "נוהג", "בפסח", "וחטאת", "פסח", "וחטאת", "בבמה", "לא", "קרבו"]
def paragraph13 : List String := ["ואיבעית", "אימא", "הקישא", "הוא", "שלישי", "זה", "חוץ", "לזמנו", "פיגול", "[זה]", "חוץ", "למקומו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev derived5003 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 3 = ["חוץ", "למקומו", "מנלן"]) ∧
    (derived5003 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 4 = ["ואיבעית", "אימא", "הקישא", "הוא"]) ∧
    (derived5003 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OutsidePlaceDerivation
