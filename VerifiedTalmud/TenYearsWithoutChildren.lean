import VerifiedTalmud.Catalog
/-! 64a:3–5. Count the years of marriage and mark childlessness. After ten childless years he may not neglect the duty. Count only years in the Land: Abram’s ten years are counted from his dwelling in Canaan, so years abroad are subtracted. The twelve and three years are an example. -/
namespace Talmud.TenYearsWithoutChildren
open Catalog

def paragraph3 : List String := ["מתני׳", "נשא", "אשה", "ושהה", "עמה", "עשר", "שנים", "ולא", "ילדה", "אינו", "רשאי", "לבטל", "גירשה", "מותרת", "לינשא", "לאחר", "ורשאי", "השני", "לשהות", "עמה", "י'", "שני", "ואם", "הפילה", "מונה", "משעה", "שהפילה:"]
def paragraph4 : List String := ["גמ׳", "ת\"ר", "נשא", "אשה", "ושהה", "עמה", "עשר", "שנים", "ולא", "ילדה", "יוציא", "ויתן", "כתובה", "שמא", "לא", "זכה", "להבנות", "ממנה"]
def paragraph5 : List String := ["אע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "(בראשית", "טז,", "ג)", "מקץ", "עשר", "שנים", "לשבת", "אברם", "בארץ", "כנען", "ללמדך", "שאין", "ישיבת", "חו\"ל", "עולה", "לו", "מן", "המנין", "לפיכך", "חלה", "הוא", "או", "שחלתה", "היא", "או", "שניהם", "חבושים", "בבית", "האסורים", "אין", "עולין", "לו", "מן", "המנין"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mustTakeAnother (years : Nat) (childless : Bool) : Bool := decide (years ≥ 10) && childless
abbrev countedYears (total abroad : Nat) : Nat := total - abroad

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 57).take 2 = ["לשבת", "אברם"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     (words.drop 1).take 11 = ["נשא", "אשה", "ושהה", "עמה", "עשר", "שנים", "ולא", "ילדה", "אינו", "רשאי", "לבטל"]) ∧
    (mustTakeAnother 10 true = true ∧ mustTakeAnother 9 true = false ∧ mustTakeAnother 10 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abraham» = true ∧
     (words.drop 62).take 7 = ["שאין", "ישיבת", "חו\"ל", "עולה", "לו", "מן", "המנין"]) ∧
    (countedYears 12 3 = 9 ∧ mustTakeAnother (countedYears 12 3) true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenYearsWithoutChildren
