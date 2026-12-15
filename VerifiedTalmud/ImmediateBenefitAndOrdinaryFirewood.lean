import VerifiedTalmud.Catalog
/-! 40a:6–7. Follow Rava’s default of fuel for charcoal with later benefit. Compare wood whose use and consumption coincide. Model the reported dispute about soaking and laundering as admitting delayed benefit under Rabbi Yose. Restrict the test to this timing distinction. -/
namespace Talmud.ImmediateBenefitAndOrdinaryFirewood
open Catalog

def paragraph6 : List String := ["והאיכא", "עצים", "דמשחן", "דהנאתן", "וביעורן", "שוה", "אמר", "רבא", "סתם", "עצים", "להסקה", "הן", "עומדין"]
def paragraph7 : List String := ["ועצים", "להסקה", "תנאי", "היא", "דתניא", "אין", "מוסרין", "פירות", "שביעית", "לא", "למשרה", "ולא", "לכבוסה", "ר'", "יוסי", "אומר", "מוסרין"]

def words : List String := paragraph6 ++ paragraph7
abbrev acceptedUse (yose simultaneous : Bool) := yose || simultaneous

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 26).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["והאיכא", "עצים", "דמשחן", "דהנאתן", "וביעורן", "שוה"] ∧
     (words.drop 6).take 7 = ["אמר", "רבא", "סתם", "עצים", "להסקה", "הן", "עומדין"]) ∧
    (acceptedUse false true = true ∧ acceptedUse false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 12 = ["אין", "מוסרין", "פירות", "שביעית", "לא", "למשרה", "ולא", "לכבוסה", "ר'", "יוסי", "אומר", "מוסרין"]) ∧
    (acceptedUse true s ≠ acceptedUse false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ImmediateBenefitAndOrdinaryFirewood
