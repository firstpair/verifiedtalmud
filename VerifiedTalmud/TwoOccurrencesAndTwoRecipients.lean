import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 18a:10–13. Ravina takes the first clause to concern liquids. Assume the repetition calls for a different recipient from among liquids, food and vessels. Exclude vessels for liquid contaminated by a vessel. Test the proposed exception by admitting a vessel target only if the stronger source is specified and the exception granted. The reply denies the textual premise. -/
namespace Talmud.TwoOccurrencesAndTwoRecipients
open Catalog

def paragraph10 : List String := ["רבינא", "אמר", "מגופיה", "דקרא", "נמי", "לא", "מצית", "אמרת", "יטמא", "לטמא", "טומאת", "משקין", "דאי", "סלקא", "דעתך", "יטמא", "דסיפא", "לטמא", "טומאת", "משקין", "יטמא", "דרישא", "נמי", "לטמא", "טומאת", "משקין", "ניערבינהו", "וניכתבינהו", "(ויקרא", "יא,", "לד)", "מכל", "האוכל", "אשר", "יאכל", "אשר", "יבא", "עליו", "מים", "וכל", "משקה", "אשר", "ישתה", "בכל", "כלי", "יטמא"]
def paragraph11 : List String := ["תרי", "יטמא", "למה", "לי", "אלא", "יטמא", "דרישא", "לטמא", "טומאת", "משקין", "יטמא", "דסיפא", "לטמא", "טומאת", "אוכלין"]
def paragraph12 : List String := ["ואימא", "לטמא", "את", "הכלים", "ולאו", "ק\"ו", "הוא", "ומה", "כלי", "שמטמא", "משקה", "אין", "מטמא", "כלי", "משקין", "הבאין", "מחמת", "כלי", "אינו", "דין", "שלא", "יטמאו", "את", "הכלים"]
def paragraph13 : List String := ["ואימא", "כי", "לא", "מטמאו", "משקין", "הבאין", "מחמת", "כלי", "אבל", "משקין", "הבאין", "מחמת", "שרץ", "ה\"נ", "דמטמאו", "משקין", "הבאין", "מחמת", "שרץ", "מי", "כתיבי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev distinct1919 (liquid food vessel : Bool) := !liquid && (food || vessel)

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 0).take 1 = ["רבינא"]) else
  false

theorem textualCase (l f : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 26).take 2 = ["ניערבינהו", "וניכתבינהו"] ∧
     (words.drop 46).take 4 = ["תרי", "יטמא", "למה", "לי"]) ∧
    (distinct1919 l f false = true ↔ l = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

theorem consequence (f s e : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 100).take 6 = ["משקין", "הבאין", "מחמת", "שרץ", "מי", "כתיבי"]) ∧
    (distinct1919 false f (s && e) ≠ distinct1919 false f false ↔ f = false ∧ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> cases e <;> decide

end Talmud.TwoOccurrencesAndTwoRecipients
