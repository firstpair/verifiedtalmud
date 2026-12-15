import VerifiedTalmud.Catalog
/-! 46a:2–3. True selects the partner. Each defense limits entry to a permitted portion. The numbered identity of Eliezer ben Yaakov is unspecified. Compare availability of the entrant’s own portion with that of the unrestricted partner. -/
namespace Talmud.PartnerAndOutsiderCourtyardDefenses
open Catalog

def paragraph2 : List String := ["היה", "אחד", "מהם", "מודר", "הנאה", "מחבירו", "לא", "יכנס", "לחצר", "רבי", "אליעזר", "בן", "יעקב", "אומר", "יכול", "הוא", "לומר", "לו", "לתוך", "שלי", "אני", "נכנס", "ואיני", "נכנס", "לתוך", "שלך", "וכופין", "את", "הנודר", "למכור", "את", "חלקו"]
def paragraph3 : List String := ["היה", "אחד", "מן", "השוק", "מודר", "באחד", "מהם", "הנאה", "לא", "יכנס", "לחצר", "רבי", "אליעזר", "בן", "יעקב", "אומר", "יכול", "לומר", "לו", "לתוך", "של", "חבירך", "אני", "נכנס", "ואיני", "נכנס", "לתוך", "שלך"]

def words : List String := paragraph2 ++ paragraph3
abbrev defense (partner own other : Bool) := if partner then own else other

theorem textualCase (p : Bool) :
    ((words.drop 9).take 13 = ["רבי", "אליעזר", "בן", "יעקב", "אומר", "יכול", "הוא", "לומר", "לו", "לתוך", "שלי", "אני", "נכנס"] ∧
     (words.drop 32).take 4 = ["היה", "אחד", "מן", "השוק"] ∧
     (words.drop 51).take 5 = ["לתוך", "של", "חבירך", "אני", "נכנס"]) ∧
    (defense p true false = p ∧ defense p false true = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o a : Bool) :
    ((words.drop 18).take 8 = ["לתוך", "שלי", "אני", "נכנס", "ואיני", "נכנס", "לתוך", "שלך"] ∧
     (words.drop 51).take 9 = ["לתוך", "של", "חבירך", "אני", "נכנס", "ואיני", "נכנס", "לתוך", "שלך"]) ∧
    (defense true o a ≠ defense false o a ↔ o ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

end Talmud.PartnerAndOutsiderCourtyardDefenses
