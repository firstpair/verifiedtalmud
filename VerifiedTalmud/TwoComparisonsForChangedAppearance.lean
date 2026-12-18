import VerifiedTalmud.Catalog
/-! 3b:3–5. The question addresses Yohanan’s statement at 3b:1. The first comparison concerns an animal resembling a species outside firstborn sanctity. Model only the proposed distinction by species. In the eye example the calf belongs to an eligible species. Hold the change of appearance fixed and test the suggested restriction. -/
namespace Talmud.TwoComparisonsForChangedAppearance
open Catalog

def paragraph3 : List String := ["אלא", "מום", "קבוע", "מאי", "קא", "משמע", "לן", "דכיון", "דאישתני", "הוה", "ליה", "מומא", "תנינא", "ופיו", "דומה", "כשל", "חזיר", "הרי", "זה", "מום"]
def paragraph4 : List String := ["וכי", "תימא", "התם", "נשתנה", "בדבר", "שאין", "במינו", "קדוש", "בבכורה", "הכא", "נשתנה", "בדבר", "שבמינו", "קדוש", "בבכורה", "הא", "נמי", "תנינא", "עינו", "אחת", "גדולה", "ואחת", "קטנה"]
def paragraph5 : List String := ["ותנא", "גדולה", "גדולה", "כשל", "עגל", "וקטנה", "קטנה", "כשל", "אווז", "בשלמא", "קטנה", "כשל", "אווז", "אין", "במינו", "קדוש", "בבכורה", "אלא", "גדולה", "כשל", "עגל", "יש", "במינו", "קדוש", "בבכורה", "אלא", "לאו", "משום", "דאמרינן", "כיון", "דאישתני", "הוה", "ליה", "מומא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def context3bp1 : List String := ["הכי", "אמר", "רבי", "יוחנן", "אפי'", "מום", "קל", "והדתנן", "רחל", "שילדה", "מין", "עז", "ועז", "שילדה", "מין", "רחל", "פטורה", "מן", "הבכורה", "ואם", "יש", "בו", "מקצת", "סימנין", "חייב", "מום", "קבוע", "הוי", "לשחוט", "עליו"]
abbrev extrapolate1887 (changed eligible restrictToOutside : Bool) := changed && !(eligible && restrictToOutside)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context3bp1.drop 2).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 4 = ["ופיו", "דומה", "כשל", "חזיר"] ∧
     (words.drop 22).take 7 = ["התם", "נשתנה", "בדבר", "שאין", "במינו", "קדוש", "בבכורה"]) ∧
    (extrapolate1887 true false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 61).take 7 = ["גדולה", "כשל", "עגל", "יש", "במינו", "קדוש", "בבכורה"] ∧
     (words.drop 72).take 5 = ["כיון", "דאישתני", "הוה", "ליה", "מומא"]) ∧
    (extrapolate1887 true e false ≠ extrapolate1887 true e true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TwoComparisonsForChangedAppearance
