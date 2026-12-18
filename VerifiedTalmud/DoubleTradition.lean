import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:17. TRANSMISSION Simlai remains a reporter while Yehoshua ben Levi changes roles. Do not resolve the generation of Yehuda Nesia from the title alone. -/
namespace Talmud.DoubleTradition
open Catalog

inductive Role where | reporter | source deriving DecidableEq
def role (p : Person) (alternate : Bool) :=
  if p = «rabbi-yehoshua-b-levi» ∧ alternate = false ∨ p = «yehuda-nesia-bekhorot-36b» ∧ alternate = true then Role.source else .reporter

def attribution17 : List String := ["גמ׳", "רבי", "שמלאי", "ור'", "יהודה", "נשיאה", "תרוייהו", "משמיה", "דרבי", "יהושע", "בן", "לוי", "אמרי", "ואמרי", "לה", "רבי", "שמלאי", "וריב\"ל", "תרוייהו", "משום", "ר'", "יהודה", "נשיאה", "אמרי", "התרת", "בכור", "בחוצה", "לארץ", "על", "פי", "שלשה", "בני", "הכנסת", "אמר", "רבא", "ובמומין", "מובהקין"]

def participant (p : Person) : Bool :=
  if p = «yehuda-nesia-bekhorot-36b» then decide ((attribution17.drop 3).take 3 = ["ור'", "יהודה", "נשיאה"]) else
  if p = «rava» then decide ((attribution17.drop 33).take 2 = ["אמר", "רבא"]) else
  false

theorem common (b : Bool) : (participant «yehuda-nesia-bekhorot-36b» = true ∧
     participant «rava» = true ∧
     role «yehuda-nesia-bekhorot-36b» b ≠ role «rabbi-yehoshua-b-levi» b) ∧
    (role «rabbi-simlai» b = role «rabbi-yehoshua-b-levi» b ↔ b = true) := by
  refine ⟨by cases b <;> decide, ?_⟩
  cases b <;> decide

theorem identify (a b : Bool) :
    (participant «yehuda-nesia-bekhorot-36b» = true ∧
     participant «rava» = true ∧
     role «yehuda-nesia-bekhorot-36b» b ≠ role «rabbi-yehoshua-b-levi» b) ∧
    (role «rabbi-simlai» a = role «rabbi-simlai» b ∧ (role «rabbi-yehoshua-b-levi» a = role «rabbi-yehoshua-b-levi» b ↔ a = b)) := by
  refine ⟨by cases b <;> decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DoubleTradition
