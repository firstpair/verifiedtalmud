import VerifiedTalmud.Catalog
/-! 100b:12–13. Group tax, maintenance and burial as pressing needs. Compare with a locale without announcements. Treat the explanations as alternatives. Rav Nahman reports no inspection document there. Assume ordinary sales would otherwise require announcement. -/
namespace Talmud.TwoExplanationsForOmittingAnnouncement
open Catalog

def paragraph12 : List String := ["דאמרי", "נהרדעי", "לכרגא", "למזוני", "ולקבורה", "מזבנינן", "בלא", "אכרזתא"]
def paragraph13 : List String := ["ואב\"א", "כאן", "במקום", "שמכריזין", "כאן", "במקום", "שאין", "מכריזין", "דאמר", "רב", "נחמן", "מעולם", "לא", "עשו", "אגרת", "בקורת", "בנהרדעא"]

def words : List String := paragraph12 ++ paragraph13
abbrev byNeed (urgent : Bool) := !urgent
abbrev byPlace (custom : Bool) := custom

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 6 = ["לכרגא", "למזוני", "ולקבורה", "מזבנינן", "בלא", "אכרזתא"]) ∧
    (byNeed true = byPlace false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 7 = ["כאן", "במקום", "שמכריזין", "כאן", "במקום", "שאין", "מכריזין"] ∧
     (words.drop 19).take 6 = ["מעולם", "לא", "עשו", "אגרת", "בקורת", "בנהרדעא"]) ∧
    (byNeed u ≠ byPlace false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TwoExplanationsForOmittingAnnouncement
