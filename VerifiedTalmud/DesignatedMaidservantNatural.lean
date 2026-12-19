import VerifiedTalmud.Catalog
/-! 11a:21–22. The flag says whether natural intercourse. Initial contact counts. -/
namespace Talmud.DesignatedMaidservantNatural
open Catalog

def paragraph21 : List String := ["וכדרכה", "כשלא", "כדרכה", "נמי", "כדרכה", "בשפחה", "חרופה", "מיחייב", "ושלא", "כדרכה", "לא", "מיחייב", "מאי", "טעמא", "(ויקרא", "יט,", "כ)", "שכבת", "זרע", "כתיב", "ומאי", "ניעור", "כישן"]
def paragraph22 : List String := ["ואי", "בשאר", "עריות", "קא", "תני", "עשו", "גומר", "כמערה"]

def words : List String := paragraph21 ++ paragraph22
abbrev liable3605 (natural : Bool) : Bool := natural

theorem textualCase  :
    ((words.drop 4).take 8 = ["כדרכה", "בשפחה", "חרופה", "מיחייב", "ושלא", "כדרכה", "לא", "מיחייב"]) ∧
    (liable3605 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 8 = ["ואי", "בשאר", "עריות", "קא", "תני", "עשו", "גומר", "כמערה"]) ∧
    (liable3605 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DesignatedMaidservantNatural
