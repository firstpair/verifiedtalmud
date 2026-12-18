import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PrincipalRunoff
open Catalog

/- SOURCE: Bava Metzia 70a:7.
MODELING: Formalize Rabba’s objection to Rav Yosef’s first custodial proposal. Each distribution consumes one zuz with no receipts, fees or replenishment. -/

def exhausted (p : Person) (principal payouts : Nat) :=
 p=«rav-yosef-b-chiyya» ∧ principal-payouts=0

def attribution7 : List String := ["אמר", "ליה", "רבה", "לרב", "יוסף", "הני", "זוזי", "דיתמי", "היכי", "עבדינן", "להו", "אמר", "ליה", "מותבינן", "להו", "בי", "דינא", "ויהבינן", "להו", "זוזא", "זוזא", "א\"ל", "והא", "קא", "כליא", "קרנא"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((attribution7.drop 2).take 1 = ["רבה"]) else
  false

theorem last (n k : Nat) : (participant «rabbah-b-nachmani» = true) ∧
    (¬exhausted «rav-yosef-b-chiyya» n k ∧ exhausted «rav-yosef-b-chiyya» n (k+1) ↔ n=k+1) := by
  refine ⟨by decide, ?_⟩
  unfold exhausted at *
  grind

theorem stages (n a b : Nat) : (participant «rabbah-b-nachmani» = true) ∧
    (exhausted «rav-yosef-b-chiyya» (n-a) b ↔ exhausted «rav-yosef-b-chiyya» n (a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold exhausted at *
  grind

end Talmud.PrincipalRunoff
