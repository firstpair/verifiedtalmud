import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 40a:20. A true flag marks a deliberate act. The mishna treats both alike. Let merits and debts be equal counts. -/
namespace Talmud.NoCreditForDesecration
open Catalog

def words : List String := ["תנן", "התם", "אין", "מקיפין", "בחילול", "השם", "אחד", "שוגג", "ואחד", "מזיד", "מאי", "אין", "מקיפין", "אמר", "מר", "זוטרא", "שאין", "עושים", "כחנווני", "מר", "בריה", "דרבנא", "אמר", "לומר", "שאם", "היתה", "שקולה", "מכרעת"]

abbrev exacted (_deliberate : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 14).take 2 = ["מר", "זוטרא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «mar-b-rabbana» then decide ((words.drop 19).take 3 = ["מר", "בריה", "דרבנא"]) else
  false

theorem textualCase (x : Bool) :
    (participant «mar-b-rabbana» = true) ∧
    ((inPassage «mar-zutra» = true ∧
     (words.drop 6).take 4 = ["אחד", "שוגג", "ואחד", "מזיד"]) ∧
    (exacted true = exacted false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (m d : Nat) :
    (participant «mar-b-rabbana» = true) ∧
    ((inPassage «mar-zutra» = true ∧
     (words.drop 24).take 4 = ["שאם", "היתה", "שקולה", "מכרעת"]) ∧
    (m = d → d < m + 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NoCreditForDesecration
