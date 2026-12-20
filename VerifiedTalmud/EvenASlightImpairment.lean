import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44b:16. For the vessels covered by Rav Ḥiyya son of Rav Huna’s restriction, formalize the need to avoid an exception to the usual permission for detrimental flavor. Take loss in nonnegative integral units. Even a single positive unit leaves a forbidden pot exceptional on the Rabbis’ premise. Rescaling a positive loss by any additional amount preserves the objection. -/
namespace Talmud.EvenASlightImpairment
open Catalog

def words : List String := ["ורבנן", "קדירה", "בת", "יומא", "נמי", "לא", "אפשר", "דלא", "פגמה", "פורתא"]
def context44bp15 : List String := ["ורבי", "עקיבא", "כדרב", "חייא", "בריה", "דרב", "הונא", "דאמר", "לא", "אסרה", "תורה", "אלא", "בקדירה", "בת", "יומא", "הלכך", "לאו", "נותן", "טעם", "לפגם", "הוא"]
def context44bp14 : List String := ["ורבנן", "גיעולי", "נכרים", "נמי", "חידוש", "הוא", "דהא", "כל", "נותן", "טעם", "לפגם", "מותר", "דגמרינן", "מנבילה", "והכא", "אסור"]


def exceptional (forbidden : Bool) (loss : Nat) := forbidden && decide (0 < loss)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context44bp15.drop 0).take 2 = ["ורבי", "עקיבא"]) else
  if p = «rav-hiyya-b-rav-huna» then decide ((context44bp15.drop 2).take 5 = ["כדרב", "חייא", "בריה", "דרב", "הונא"]) else
  false

theorem freshPot (loss : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-hiyya-b-rav-huna» = true ∧
     (context44bp15.drop 8).take 7 = ["לא", "אסרה", "תורה", "אלא", "בקדירה", "בת", "יומא"] ∧
     (words.drop 1).take 3 = ["קדירה", "בת", "יומא"]) ∧
    (exceptional true loss = false ↔ loss = 0) := by
  refine ⟨by decide, ?_⟩
  simp [exceptional]

theorem smallestLoss (n d : Nat) :
    ((context44bp14.drop 7).take 5 = ["כל", "נותן", "טעם", "לפגם", "מותר"] ∧
     (words.drop 5).take 5 = ["לא", "אפשר", "דלא", "פגמה", "פורתא"]) ∧
    (exceptional true (n+1) = true ∧ exceptional true (n+1+d) = true) := by
  refine ⟨by decide, ?_⟩
  simp [exceptional] <;> omega

end Talmud.EvenASlightImpairment
