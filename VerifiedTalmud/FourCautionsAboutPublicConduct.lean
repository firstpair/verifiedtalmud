import VerifiedTalmud.Catalog
/-! 43b:17–20. The first caution concerns possible imitation of table companions. The second concerns the reputation for negligence attached to arriving last. Record exposure to either concern without predicting behavior. The added cautions cover a long stride and a proud bearing, with Isaiah quoted for the latter. Model their scope alone, leaving the reported physiological effects outside the claim. -/
namespace Talmud.FourCautionsAboutPublicConduct
open Catalog

def paragraph17 : List String := ["ואל", "יסב", "בחבורה", "של", "עמי", "הארץ", "מאי", "טעמא", "דילמא", "אתי", "לאמשוכי", "בתרייהו"]
def paragraph18 : List String := ["ואל", "יכנס", "אחרונה", "לבית", "המדרש", "משום", "דקרו", "ליה", "פושע"]
def paragraph19 : List String := ["וי\"א", "אף", "לא", "יפסיע", "פסיעה", "גסה", "דאמר", "מר", "פסיעה", "גסה", "נוטלת", "אחד", "מת\"ק", "ממאור", "עיניו", "של", "אדם", "מאי", "תקנתיה", "להדריה", "בקדושא", "דבי", "שמשי"]
def paragraph20 : List String := ["ואל", "יהלך", "בקומה", "זקופה", "דאמר", "מר", "המהלך", "בקומה", "זקופה", "אפילו", "ארבע", "אמות", "כאילו", "דוחק", "רגלי", "שכינה", "דכתיב", "(ישעיהו", "ו,", "ג)", "מלא", "כל", "הארץ", "כבודו:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev common1489 (meal last : Bool) := meal || last
abbrev extended1489 (meal last stride proud : Bool) := common1489 meal last || stride || proud

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 61).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (m l : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 8).take 4 = ["דילמא", "אתי", "לאמשוכי", "בתרייהו"] ∧
     (words.drop 17).take 4 = ["משום", "דקרו", "ליה", "פושע"]) ∧
    (common1489 m l = true ∧ m = false ↔ m = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> decide

theorem consequence (m l s p : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 21).take 6 = ["וי\"א", "אף", "לא", "יפסיע", "פסיעה", "גסה"] ∧
     (words.drop 44).take 4 = ["ואל", "יהלך", "בקומה", "זקופה"] ∧
     (words.drop 64).take 4 = ["מלא", "כל", "הארץ", "כבודו:"]) ∧
    (extended1489 m l s p ≠ common1489 m l ↔ m = false ∧ l = false ∧ (s = true ∨ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> cases s <;> cases p <;> decide

end Talmud.FourCautionsAboutPublicConduct
