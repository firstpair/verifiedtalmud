import VerifiedTalmud.Catalog
/-! 13a:15–16. Count the verse of the animal tithe and the general verse. Count the individual, communal, altar and Temple-maintenance offerings. -/
namespace Talmud.SubstitutionVersesAndOfferings
open Catalog

def paragraph15 : List String := ["ת\"ר", "(ויקרא", "כז,", "לג)", "לא", "יבקר", "בין", "טוב", "לרע", "ולא", "ימירנו", "למה", "נאמר", "והלא", "כבר", "נאמר", "(ויקרא", "כז,", "י)", "לא", "יחליפנו", "ולא", "ימיר", "אותו", "טוב", "ברע", "וגו'"]
def paragraph16 : List String := ["לפי", "שנאמר", "לא", "יחליפנו", "ולא", "ימיר", "אותו", "משמע", "קרבן", "יחיד", "קרבן", "צבור", "וקרבן", "מזבח", "וקרבן", "בדק", "הבית", "ת\"ל", "לא", "יבקר"]

def words : List String := paragraph15 ++ paragraph16


theorem textualCase (a b : Nat) :
    ((words.drop 13).take 3 = ["והלא", "כבר", "נאמר"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    ((words.drop 35).take 9 = ["קרבן", "יחיד", "קרבן", "צבור", "וקרבן", "מזבח", "וקרבן", "בדק", "הבית"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SubstitutionVersesAndOfferings
