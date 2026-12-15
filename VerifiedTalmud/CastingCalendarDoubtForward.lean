import VerifiedTalmud.Catalog
/-! 20b:13–14. Model Zeira’s report in Nahman’s name for the Sukkot example. The extra day follows the nominal fifteenth. Assume the actual date is one ahead of the local count as in the question. Do not assume the proposed calendar occurred. -/
namespace Talmud.CastingCalendarDoubtForward
open Catalog

def paragraph13 : List String := ["אמר", "רבי", "זירא", "אמר", "רב", "נחמן", "כל", "ספיקא", "לקמיה", "שדינן", "למימרא", "דחמיסר", "ושיתסר", "עבדינן", "ארביסר", "לא", "עבדינן"]
def paragraph14 : List String := ["וליעבד", "נמי", "ארביסר", "דלמא", "חסרוה", "לאב", "וחסרוה", "לאלול"]

def words : List String := paragraph13 ++ paragraph14
abbrev observed (day : Nat) := day = 15 ∨ day = 16

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 4 = ["כל", "ספיקא", "לקמיה", "שדינן"] ∧
     (words.drop 11).take 6 = ["דחמיסר", "ושיתסר", "עבדינן", "ארביסר", "לא", "עבדינן"]) ∧
    (observed d ↔ 15 ≤ d ∧ d ≤ 16) := by
  refine ⟨by decide, ?_⟩
  unfold observed; omega

theorem consequence (d : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 8 = ["וליעבד", "נמי", "ארביסר", "דלמא", "חסרוה", "לאב", "וחסרוה", "לאלול"]) ∧
    (d + 1 = 15 → d = 14 ∧ ¬ observed d) := by
  refine ⟨by decide, ?_⟩
  unfold observed; omega

end Talmud.CastingCalendarDoubtForward
