import VerifiedTalmud.Catalog
/-! 13b:16–17. Valuations, dedications and consecrations. The first flag marks that he drank wine, the second a listed topic. Rulings on impurity and purity, a second barred area beside the valuations. -/
namespace Talmud.NoRulingsAfterWine
open Catalog

def paragraph16 : List String := ["ת\"ר", "(ויקרא", "י,", "י)", "ולהבדיל", "בין", "הקודש", "ובין", "החול", "אלו", "דמין", "וערכין", "חרמין", "והקדשות"]
def paragraph17 : List String := ["בין", "הטמא", "ובין", "הטהור", "אלו", "טמאות", "וטהרות", "ולהורות", "זו", "הוראה", "את", "כל", "החוקים", "אלו", "מדרשות", "אשר", "דבר", "ה'", "זו", "הלכה", "ביד", "משה", "זה", "תלמוד"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayRule (drankWine topicListed : Bool) : Bool := !drankWine || !topicListed
abbrev barredAreas (valuations impurity : Bool) : Nat := (if valuations then 1 else 0) + (if impurity then 1 else 0)

theorem textualCase (t : Bool) :
    ((words.drop 9).take 5 = ["אלו", "דמין", "וערכין", "חרמין", "והקדשות"]) ∧
    (mayRule true true = false ∧ mayRule false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 14).take 7 = ["בין", "הטמא", "ובין", "הטהור", "אלו", "טמאות", "וטהרות"]) ∧
    (barredAreas true true = 2 ∧ mayRule true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoRulingsAfterWine
