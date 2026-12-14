import VerifiedTalmud.Catalog
/-! 41b:7–8. The first flag marks the handful offered with improper intent, the second the frankincense offered in silence. Silence follows the first intention. Outcomes: 0 valid, 1 disqualified without karet, 2 piggul with karet. When the improper placement comes last it only disqualifies; when it comes first and the rest follow in silence, it is piggul. -/
namespace Talmud.FirstIntentionCarriesThePiggul
open Catalog

def paragraph7 : List String := ["א\"ר", "שמעון", "בן", "לקיש", "לא", "תימא", "טעמא", "דר'", "מאיר", "דקסבר", "מפגלין", "בחצי", "מתיר", "אלא", "הכא", "במאי", "עסקינן", "כגון", "שנתן", "את", "הקומץ", "במחשבה", "והלבונה", "בשתיקה", "קסבר", "כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה"]
def paragraph8 : List String := ["ממאי", "מדקתני", "לפיכך", "אם", "נתן", "כולן", "כתיקנן", "ואחת", "שלא", "כתיקנה", "פסול", "ואין", "בו", "כרת", "הא", "אחת", "שלא", "כתיקנה", "וכולן", "כתיקנן", "פיגול"]

def words : List String := paragraph7 ++ paragraph8
abbrev piggul (firstIntent laterSilent : Bool) : Bool := firstIntent && laterSilent
abbrev outcome (improperFirst improperLast : Bool) : Nat := if improperFirst then 2 else if improperLast then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-meir» then decide ((words.drop 8).take 2 = ["מאיר", "דקסבר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 8 = ["קסבר", "כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה"]) ∧
    (piggul true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 11 = ["אם", "נתן", "כולן", "כתיקנן", "ואחת", "שלא", "כתיקנה", "פסול", "ואין", "בו", "כרת"]) ∧
    (outcome true false = 2 ∧ outcome false true = 1 ∧ outcome false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstIntentionCarriesThePiggul
