import VerifiedTalmud.Catalog
/-! 20b:9–11. Collect meat status and the possibility of prohibition and permission in the last flag. Compare the conjunction with accepting either form of impurity. The human case has severe impurity alone. This concerns inclusion under this derivation only. -/
namespace Talmud.TwoGradesInTheBloodAnalogy
open Catalog

def paragraph9 : List String := ["גמ׳", "ת\"ר", "(ויקרא", "ז,", "כו)", "כל", "דם", "לא", "תאכלו", "שומע", "אני", "אפי'", "דם", "מהלכי", "שתים", "דם", "ביצים", "דם", "חגבים", "דם", "דגים", "הכל", "בכלל", "ת\"ל", "(ויקרא", "ז,", "כו)", "לעוף", "ולבהמה"]
def paragraph10 : List String := ["מה", "עוף", "ובהמה", "מיוחדין", "שיש", "בהן", "טומאה", "קלה", "וטומאה", "חמורה", "ויש", "בהן", "איסור", "והיתר", "והן", "מין", "בשר", "אף", "כל", "שיש", "בהן", "טומאה", "קלה"]
def paragraph11 : List String := ["אוציא", "דם", "מהלכי", "שתים", "שיש", "בהן", "טומאה", "חמורה", "ואין", "בהם", "טומאה", "קלה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev fits1936 (light severe rest : Bool) := light && severe && rest

theorem textualCase (l s r : Bool) :
    ((words.drop 27).take 2 = ["לעוף", "ולבהמה"] ∧
     (words.drop 35).take 4 = ["טומאה", "קלה", "וטומאה", "חמורה"] ∧
     (words.drop 39).take 7 = ["ויש", "בהן", "איסור", "והיתר", "והן", "מין", "בשר"]) ∧
    (fits1936 l s r ≠ ((l || s) && r) ↔ l ≠ s ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> cases r <;> decide

theorem consequence (l r : Bool) :
    ((words.drop 52).take 4 = ["אוציא", "דם", "מהלכי", "שתים"] ∧
     (words.drop 56).take 8 = ["שיש", "בהן", "טומאה", "חמורה", "ואין", "בהם", "טומאה", "קלה"]) ∧
    (fits1936 l true r = false ↔ l = false ∨ r = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

end Talmud.TwoGradesInTheBloodAnalogy
