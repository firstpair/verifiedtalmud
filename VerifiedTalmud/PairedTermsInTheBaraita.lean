import VerifiedTalmud.Catalog
/-! 57a:14–17. Model the lexical explanation of the wording only. Keep prohibition and liability distinct. Test the difference between the two suggested pairs while preserving their respective opposites. -/
namespace Talmud.PairedTermsInTheBaraita
open Catalog

def paragraph14 : List String := ["ועל", "הגזל", "בן", "נח", "נהרג", "והתניא", "על", "הגזל", "גנב", "וגזל", "וכן", "יפת", "תואר", "וכן", "כיוצא", "בהן", "כותי", "בכותי", "וכותי", "בישראל", "אסור", "וישראל", "בכותי", "מותר", "ואם", "איתא", "ניתני", "חייב"]
def paragraph15 : List String := ["משום", "דקבעי", "למיתני", "סיפא", "ישראל", "בכותי", "מותר", "תנא", "רישא", "אסור"]
def paragraph16 : List String := ["והא", "כל", "היכא", "דאית", "ליה", "חיובא", "מיתנא", "קתני", "דקתני", "רישא", "על", "שפיכות", "דמים", "כותי", "בכותי", "וכותי", "בישראל", "חייב", "ישראל", "בכותי", "פטור"]
def paragraph17 : List String := ["התם", "היכי", "ליתני", "ליתני", "אסור", "ומותר", "והתניא", "כותי", "ורועי", "בהמה", "דקה", "לא", "מעלין", "ולא", "מורידין"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
inductive Term where | permitted | prohibited | exempt | liable deriving DecidableEq
def opposite : Term → Term
  | .permitted => .prohibited
  | .prohibited => .permitted
  | .exempt => .liable
  | .liable => .exempt

theorem textualCase  :
    ((words.drop 28).take 10 = ["משום", "דקבעי", "למיתני", "סיפא", "ישראל", "בכותי", "מותר", "תנא", "רישא", "אסור"]) ∧
    (opposite .permitted = .prohibited ∧ opposite .permitted ≠ .liable) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Term) :
    ((words.drop 55).take 4 = ["חייב", "ישראל", "בכותי", "פטור"] ∧
     (words.drop 62).take 3 = ["ליתני", "אסור", "ומותר"]) ∧
    (opposite .exempt = .liable ∧ opposite .exempt ≠ opposite .permitted ∧ opposite (opposite t) = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PairedTermsInTheBaraita
