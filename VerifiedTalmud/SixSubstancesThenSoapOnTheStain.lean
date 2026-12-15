import VerifiedTalmud.Catalog
/-! 62a:8–10. Six substances did not remove the stain, then soap did: the items are impure, since the stain resisted the six; had the seventh come first it might have removed it. Applied counts the substances used in all. Shmuel; anyone the model marks as asking is he. Rav Yehuda explains kamonya in the same paragraph. -/
namespace Talmud.SixSubstancesThenSoapOnTheStain
open Catalog

def paragraph8 : List String := ["קמוניא", "אמר", "רב", "יהודה", "שלוף", "דוץ", "ואשלג", "אמר", "שמואל", "שאלתינהו", "לנחותי", "ימא", "ואמרו", "אשלגא", "שמיה", "ומשתכח", "ביני", "נקבי", "מרגניתא", "ומפקי", "לה", "ברמצא", "דפרזלא"]
def paragraph9 : List String := ["הטבילו", "ועשה", "[כו']", "תנו", "רבנן", "העביר", "עליו", "שבעה", "סמנין", "ולא", "עבר", "צפון", "ועבר", "טהרותיו", "טמאות"]
def paragraph10 : List String := ["צפון", "צבע", "נמי", "מעבר", "אלא", "העביר", "עליו", "ששה", "סמנין", "ולא", "עבר", "העביר", "עליו", "צפון", "ועבר", "טהרותיו", "טמאות", "שאם", "העביר", "שביעי", "מתחילה", "שמא", "עבר"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev impure (applied : Nat) (soapRemoved : Bool) : Bool := decide (applied = 7) && soapRemoved
abbrev asked (p : Person) : Bool := decide (p = «shmuel-(amora)»)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 43).take 6 = ["העביר", "עליו", "ששה", "סמנין", "ולא", "עבר"]) ∧
    (impure 7 true = true ∧ impure 7 false = false ∧ impure 6 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 3 = ["שאלתינהו", "לנחותי", "ימא"]) ∧
    (∀ p : Person, asked p = true → p = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.SixSubstancesThenSoapOnTheStain
