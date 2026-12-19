import VerifiedTalmud.Catalog
/-! 58b:2–3. The flag says whether she passed butchers. No attribution. -/
namespace Talmud.ButchersMarketAttribution
open Catalog

def paragraph2 : List String := ["ת\"ר", "לבשה", "שלשה", "חלוקות", "הבדוקין", "לה", "אם", "יכולה", "לתלות", "תולה", "ואפילו", "בתחתון", "אין", "יכולה", "לתלות", "אינה", "תולה", "ואפי'", "בעליון"]
def paragraph3 : List String := ["כיצד", "עברה", "בשוק", "של", "טבחים", "תולה", "אפילו", "בתחתון", "לא", "עברה", "בשוק", "של", "טבחים", "אף", "בעליון", "אינה", "תולה"]

def words : List String := paragraph2 ++ paragraph3
abbrev attribute4861 (butchers : Bool) : Bool := butchers

theorem textualCase  :
    ((words.drop 20).take 7 = ["עברה", "בשוק", "של", "טבחים", "תולה", "אפילו", "בתחתון"]) ∧
    (attribute4861 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 9 = ["לא", "עברה", "בשוק", "של", "טבחים", "אף", "בעליון", "אינה", "תולה"]) ∧
    (attribute4861 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ButchersMarketAttribution
