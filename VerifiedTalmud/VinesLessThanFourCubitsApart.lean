import VerifiedTalmud.Catalog
/-! 102b:4–6. The number is the gap in cubits, the flag says we follow Rabbi Shimon (plain ר"ש in the Mishnah, taken as Rabbi Shimon bar Yoḥai). He says it is not a vineyard; the Sages say it is, viewing the middle vines as absent. The first flag says the middle items are likely to be removed, the second that we follow Rabbi Shimon. People do not plant vines to uproot them, but a body may be laid down at twilight and moved later; so he disregards only what is likely to be removed. -/
namespace Talmud.VinesLessThanFourCubitsApart
open Catalog

def paragraph4 : List String := ["(דתניא)", "כרם", "הנטוע", "על", "פחות", "מארבע", "אמות", "ר\"ש", "אומר", "אינו", "כרם", "וחכמים", "אומרים", "הרי", "זה", "כרם", "ורואין", "את", "האמצעים", "כאילו", "אינן"]
def paragraph5 : List String := ["קשיא", "דרבנן", "אדרבנן", "וקשיא", "דר\"ש", "אדרבי", "שמעון"]
def paragraph6 : List String := ["דרבי", "שמעון", "אדר'", "שמעון", "לא", "קשיא", "התם", "לא", "נטעי", "אינשי", "אדעתא", "ליעקר", "הכא", "זימנין", "דמיתרמא", "ליה", "בין", "השמשות", "ומיקרי", "ומנחי", "ליה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev isVineyard (gapCubits : Nat) (shimonView : Bool) : Bool := !(shimonView && decide (gapCubits < 4))
abbrev middleIgnored (likelyRemoved shimonView : Bool) : Bool := shimonView && likelyRemoved

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 4 = ["ר\"ש", "אומר", "אינו", "כרם"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 6 = ["כרם", "הנטוע", "על", "פחות", "מארבע", "אמות"]) ∧
    (isVineyard 3 true = false ∧ isVineyard 3 false = true ∧ isVineyard 4 s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 34).take 6 = ["התם", "לא", "נטעי", "אינשי", "אדעתא", "ליעקר"]) ∧
    (middleIgnored true true = true ∧ middleIgnored false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VinesLessThanFourCubitsApart
