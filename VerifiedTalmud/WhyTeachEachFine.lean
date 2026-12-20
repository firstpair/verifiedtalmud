import VerifiedTalmud.Catalog
/-! 53a:3, 53a:4, 53a:5. Test an analogy with three possible distinguishing features. Permission to reason from a fine only helps when no objection among those features survives. Use complete loss in the case of teruma and the special restriction on causing impurity for ordinary food in the Land. Either proposed ground obstructs the analogy even if fines may be compared. The mixture might have been singled out as frequent. Even when neither earlier feature applies this one difference blocks transfer. The subsequent libation question raises its own further issue. -/
namespace Talmud.WhyTeachEachFine
open Catalog

def paragraph3 : List String := ["ולמאן", "דיליף", "קנסא", "מקנסא", "כל", "הני", "למה", "לי"]
def paragraph4 : List String := ["צריכא", "דאי", "תנא", "מטמא", "אי", "תרומה", "הוה", "אמינא", "משום", "דקא", "מפסיד", "לה", "לגמרי", "ואי", "מטמא", "חולין", "משום", "דאסור", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל", "אבל", "מדמע", "אימא", "לא"]
def paragraph5 : List String := ["ואי", "אשמעינן", "מדמע", "משום", "דשכיח", "אבל", "מטמא", "דלא", "שכיח", "אימא", "לא"]
def context53ap2 : List String := ["ואידך", "קנסא", "הוא", "ומקנסא", "לא", "ילפינן"]
def context53ap6 : List String := ["ואי", "אשמעינן", "מטמא", "ומדמע", "משום", "דלא", "קים", "ליה", "בדרבה", "מיניה"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5

def infer (allow seriousLoss specialBan frequent : Bool) :=
  allow && !(seriousLoss || specialBan || frequent)

theorem transfer (l b f : Bool) :
    ((context53ap2.drop 1).take 5 = ["קנסא", "הוא", "ומקנסא", "לא", "ילפינן"] ∧
     (words.drop 0).take 8 = ["ולמאן", "דיליף", "קנסא", "מקנסא", "כל", "הני", "למה", "לי"]) ∧
    (infer true l b f ≠ infer false l b f ↔ l = false ∧ b = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> cases f <;> decide

theorem impurity (allow : Bool) :
    ((words.drop 12).take 9 = ["אי", "תרומה", "הוה", "אמינא", "משום", "דקא", "מפסיד", "לה", "לגמרי"] ∧
     (words.drop 21).take 10 = ["ואי", "מטמא", "חולין", "משום", "דאסור", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל"]) ∧
    (infer allow true false false = false ∧ infer allow false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases allow <;> decide

theorem frequency (f : Bool) :
    ((context53ap6.drop 4).take 6 = ["משום", "דלא", "קים", "ליה", "בדרבה", "מיניה"] ∧
     (words.drop 37).take 9 = ["מדמע", "משום", "דשכיח", "אבל", "מטמא", "דלא", "שכיח", "אימא", "לא"]) ∧
    (infer true false false f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhyTeachEachFine
