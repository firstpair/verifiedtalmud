import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 108b:12. Mar Ukva reports Shmuel’s permission for prior preparation, challenged when extended to extra actions.
MODEL: Compare the broad application with the objection limiting it. This concerns Sabbath classification only.
-/
namespace Talmud.SalvePermissionScope
open Catalog

def test (v w : Person) (r p e : Prop) := v=«mar-ukva» ∧ w=«shmuel-(amora)» ∧ (p ∧ (r → ¬e))

def attribution12 : List String := ["אמר", "מר", "עוקבא", "אמר", "שמואל", "שורה", "אדם", "קילורין", "מע\"ש", "ונותן", "על", "גב", "עיניו", "בשבת", "ואינו", "חושש", "בר", "ליואי", "הוי", "קאי", "קמיה", "דמר", "עוקבא", "חזייה", "דהוה", "מייץ", "ופתח", "אמר", "ליה", "כולי", "האי", "ודאי", "לא", "שרא", "מר", "שמואל", "שלח", "ליה", "רבי", "ינאי", "למר", "עוקבא", "לישדר", "לן", "מר", "מהנך", "קילורין", "דמר", "שמואל", "שלח", "ליה", "שדורי", "משדרנא", "לך", "דלא", "תימא", "צר", "עין", "אנא", "אלא", "הכי", "אמר", "שמואל", "טובה", "טיפת", "צונן", "שחרית", "ורחיצת", "ידים", "ורגלים", "בחמין", "ערבית", "מכל", "קילורין", "שבעולם", "תניא", "נמי", "הכי", "אמר", "רבי", "מונא", "משום", "רבי", "יהודה", "טובה", "טיפת", "צונן", "שחרית", "ורחיצת", "ידים", "ורגלים", "ערבית", "מכל", "קילורין", "שבעולם"]

def participant (p : Person) : Bool :=
  if p = «bar-livaei-before-mar-ukva» then decide ((attribution12.drop 16).take 2 = ["בר", "ליואי"]) else
  if p = «rabbi-yannai» then decide ((attribution12.drop 38).take 2 = ["רבי", "ינאי"]) else
  if p = «rabbi-mona-shabbat» then decide ((attribution12.drop 79).take 2 = ["רבי", "מונא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution12.drop 82).take 2 = ["רבי", "יהודה"]) else
  false

theorem criterion (p e : Prop) :
    (participant «bar-livaei-before-mar-ukva» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rabbi-mona-shabbat» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (test «mar-ukva» «shmuel-(amora)» False p e ∧ ¬test «mar-ukva» «shmuel-(amora)» True p e ↔ p ∧ e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«mar-ukva»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r p : Prop) :
    (participant «bar-livaei-before-mar-ukva» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rabbi-mona-shabbat» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (test «mar-ukva» «shmuel-(amora)» r p False ∧ ¬test «mar-ukva» «shmuel-(amora)» r p True ↔ p ∧ r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«mar-ukva»,«shmuel-(amora)»] at * <;> grind

end Talmud.SalvePermissionScope
