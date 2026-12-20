import VerifiedTalmud.Catalog
/-! 35b:4, 35b:17–18. Rabbi Abbahu reports Reish Lakish’s exemption from the great teruma in the early case. Compare taking it late, holding fixed both the great portion already given and any outstanding portion of the tithe. After the great teruma has been removed, keep track of remaining dues. Failure to remove poor tithe alone still supplies an independent prohibition. Each flag denotes a due that applies and remains unpaid. -/
namespace Talmud.RemainingDuesOnMatza
open Catalog

def paragraph4 : List String := ["מעשר", "ראשון", "שנטלה", "תרומתו", "וכו':", "פשיטא", "דכיון", "שנטלה", "תרומתו", "חולין", "הוי"]
def paragraph17 : List String := ["תנו", "רבנן", "יכול", "יוצא", "אדם", "ידי", "חובתו", "בטבל", "שלא", "נתקן", "כל", "טבל", "נמי", "הא", "לא", "נתקן"]
def paragraph18 : List String := ["אלא", "בטבל", "שלא", "נתקן", "כל", "צורכו", "שנטלה", "ממנו", "תרומה", "גדולה", "ולא", "נטלה", "ממנו", "תרומת", "מעשר", "[מעשר]", "ראשון", "ולא", "מעשר", "שני", "ואפילו", "מעשר", "עני", "מנין"]
def context35bp6 : List String := ["דאמר", "ר'", "אבהו", "אמר", "רבי", "שמעון", "בן", "לקיש", "מעשר", "ראשון", "שהקדימו", "בשיבלים", "פטור", "מתרומה", "גדולה", "שנאמר", "(במדבר", "יח,", "כו)", "והרמותם", "ממנו", "תרומת", "ה'", "מעשר", "מן", "המעשר", "מעשר", "מן", "המעשר", "אמרתי", "לך", "ולא", "תרומה", "גדולה", "ותרומת", "מעשר", "מן", "המעשר"]
def context35bp5 : List String := ["לא", "צריכא", "שהקדימו", "בשיבלים", "ונטלה", "הימנו", "תרומת", "מעשר", "ולא", "נטלה", "הימנו", "תרומה", "גדולה", "וכדרבי", "אבהו"]
def context35bp19 : List String := ["תלמוד", "לומר", "(דברים", "טז,", "ג)", "לא", "תאכל", "עליו", "חמץ", "מי", "שאיסורו", "משום", "בל", "תאכל", "עליו", "חמץ", "יצא", "זה", "שאין", "איסורו", "משום", "בל", "תאכל", "חמץ", "אלא", "משום", "בל", "תאכל", "טבל"]
def words : List String := paragraph4 ++ paragraph17 ++ paragraph18

def cleared (early large titheDue : Bool) := (early || large) && !titheDue
def stillUntithed (levite second poor : Bool) := levite || second || poor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context35bp6.drop 2).take 2 = ["אבהו", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context35bp6.drop 4).take 4 = ["רבי", "שמעון", "בן", "לקיש"]) else
  false

theorem priorLevy (g t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context35bp5.drop 2).take 2 = ["שהקדימו", "בשיבלים"] ∧
     (words.drop 6).take 5 = ["דכיון", "שנטלה", "תרומתו", "חולין", "הוי"]) ∧
    (cleared true g t ≠ cleared false g t ↔ g = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases t <;> decide

theorem partialCorrection (l s p : Bool) :
    ((context35bp19.drop 24).take 5 = ["אלא", "משום", "בל", "תאכל", "טבל"] ∧
     (words.drop 21).take 6 = ["כל", "טבל", "נמי", "הא", "לא", "נתקן"] ∧
     (words.drop 33).take 4 = ["שנטלה", "ממנו", "תרומה", "גדולה"] ∧
     (words.drop 47).take 3 = ["ואפילו", "מעשר", "עני"]) ∧
    (stillUntithed l s p ≠ stillUntithed l s false ↔ l = false ∧ s = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> cases p <;> decide

end Talmud.RemainingDuesOnMatza
