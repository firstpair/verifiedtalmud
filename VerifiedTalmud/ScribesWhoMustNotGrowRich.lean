import VerifiedTalmud.Catalog
/-! 50b:10–11. Twenty-four (כ״ד), so the scribes would not grow rich and stop writing. First flag: their fathers accepted the custom; second: the children themselves could keep it. Once the fathers accepted it, the children are bound even if they cannot. -/
namespace Talmud.ScribesWhoMustNotGrowRich
open Catalog

def paragraph10 : List String := ["אלא", "שכר", "כותבין", "מאי", "טעמא", "א\"ר", "יהושע", "בן", "לוי", "כ\"ד", "תעניות", "ישבו", "אנשי", "כנסת", "הגדולה", "על", "כותבי", "ספרים", "תפילין", "ומזוזות", "שלא", "יתעשרו", "שאילמלי", "מתעשרין", "אין", "כותבין:", "ת\"ר", "כותבי", "ספרים", "תפילין", "ומזוזות", "הן", "ותגריהן", "ותגרי", "תגריהן", "וכל", "העוסקין", "במלאכת", "שמים", "לאיתויי", "מוכרי", "תכלת", "אינן", "רואין", "סימן", "ברכה", "לעולם", "ואם", "עוסקין", "לשמה", "רואין:"]
def paragraph11 : List String := ["בני", "ביישן", "נהוג", "דלא", "הוו", "אזלין", "מצור", "לצידון", "במעלי", "שבתא", "אתו", "בנייהו", "קמיה", "דר'", "יוחנן", "אמרו", "לו", "אבהתין", "אפשר", "להו", "אנן", "לא", "אפשר", "לן", "אמר", "להו", "כבר", "קיבלו", "אבותיכם", "עליהם", "שנאמר", "(משלי", "א,", "ח)", "שמע", "בני", "מוסר", "אביך", "ואל", "תטוש", "תורת", "אמך:"]

def words : List String := paragraph10 ++ paragraph11
abbrev fasts : Nat := 24
abbrev keepCustom (fathersAccepted : Bool) (childrenCan : Bool) : Bool := fathersAccepted || childrenCan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 65).take 1 = ["יוחנן"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 7 = ["ישבו", "אנשי", "כנסת", "הגדולה", "על", "כותבי", "ספרים"]) ∧
    (fasts = 24 ∧ (k < fasts → k ≤ 23)) := by
  refine ⟨by decide, ?_⟩
  unfold fasts
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 77).take 4 = ["כבר", "קיבלו", "אבותיכם", "עליהם"]) ∧
    (keepCustom true c = true ∧ keepCustom false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ScribesWhoMustNotGrowRich
