import VerifiedTalmud.Catalog
/-! 73a:6–9. Count each listed labor once: eleven from sowing to baking, thirteen from shearing to tearing, seven from trapping the deer to cutting, eight from writing to carrying out; forty less one. Two letters are the measure for writing and for erasing in order to write. -/
namespace Talmud.ThirtyNinePrimaryLabors
open Catalog

def paragraph6 : List String := ["מתני׳", "אבות", "מלאכות", "ארבעים", "חסר", "אחת", "הזורע", "והחורש", "והקוצר", "והמעמר", "והדש", "והזורה", "הבורר", "הטוחן", "והמרקד", "והלש", "והאופה"]
def paragraph7 : List String := ["הגוזז", "את", "הצמר", "המלבנו", "והמנפצו", "והצובעו", "והטווה", "והמיסך", "והעושה", "שתי", "בתי", "נירין", "והאורג", "שני", "חוטין", "והפוצע", "שני", "חוטין", "הקושר", "והמתיר", "והתופר", "שתי", "תפירות", "הקורע", "על", "מנת", "לתפור", "[שתי", "תפירות]"]
def paragraph8 : List String := ["הצד", "צבי", "השוחטו", "והמפשיטו", "המולחו", "והמעבד", "את", "עורו", "והממחקו", "והמחתכו"]
def paragraph9 : List String := ["הכותב", "שתי", "אותיות", "והמוחק", "על", "מנת", "לכתוב", "שתי", "אותיות", "הבונה", "והסותר", "המכבה", "והמבעיר", "המכה", "בפטיש", "המוציא", "מרשות", "לרשות", "הרי", "אלו", "אבות", "מלאכות", "ארבעים", "חסר", "אחת:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev laborsTotal (field garment hide building : Nat) : Nat := field + garment + hide + building
abbrev liableForWriting (letters : Nat) : Prop := 2 ≤ letters

theorem textualCase (a b c d : Nat) :
    ((words.drop 1).take 5 = ["אבות", "מלאכות", "ארבעים", "חסר", "אחת"]) ∧
    (a = 11 → b = 13 → c = 7 → d = 8 → laborsTotal a b c d = 39) := by
  refine ⟨by decide, ?_⟩
  unfold laborsTotal
  omega

theorem consequence (l : Nat) :
    ((words.drop 56).take 9 = ["הכותב", "שתי", "אותיות", "והמוחק", "על", "מנת", "לכתוב", "שתי", "אותיות"]) ∧
    (l = 2 → liableForWriting l) := by
  refine ⟨by decide, ?_⟩
  unfold liableForWriting
  omega

end Talmud.ThirtyNinePrimaryLabors
