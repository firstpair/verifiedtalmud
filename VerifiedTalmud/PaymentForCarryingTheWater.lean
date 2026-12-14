import VerifiedTalmud.Catalog
/-! 58b:8–9. His water is cave water and his ashes are ashes of burnt wood: payment for sprinkling or sanctifying is forbidden. The second flag marks payment for that service. The mishna speaks of the payment for bringing and filling the water, which is permitted, and the baraita of payment for sprinkling and sanctifying. -/
namespace Talmud.PaymentForCarryingTheWater
open Catalog

def paragraph8 : List String := ["תנן", "המקדש", "בתרומות", "ובמעשרות", "ובמתנות", "במי", "חטאת", "ובאפר", "פרה", "הרי", "זו", "מקודשת", "ואף", "על", "פי", "ישראל", "ורמינהו", "הנוטל", "שכר", "לדון", "דיניו", "בטלים", "להעיד", "עדותו", "בטלה", "להזות", "ולקדש", "מימיו", "מי", "מערה", "ואפרו", "אפר", "מקלה"]
def paragraph9 : List String := ["אמר", "אביי", "לא", "קשיא", "כאן", "בשכר", "הבאה", "ומילוי", "כאן", "בשכר", "הזאה", "וקידוש"]

def words : List String := paragraph8 ++ paragraph9
abbrev paymentAllowed (carryingFilling sprinkling : Bool) : Bool := carryingFilling && !sprinkling

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 33).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 25).take 5 = ["להזות", "ולקדש", "מימיו", "מי", "מערה"]) ∧
    (paymentAllowed c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 38).take 3 = ["בשכר", "הבאה", "ומילוי"]) ∧
    (paymentAllowed true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PaymentForCarryingTheWater
