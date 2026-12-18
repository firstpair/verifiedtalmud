import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 35b:1–2. On one reading it establishes a full sale. The passage does not allocate the views between Rav Aḥa and Ravina, whose catalog namesakes remain unresolved. The debtor may have avoided court out of embarrassment. Holding voluntary transfer fixed, that explanation switches the classification and permits reversal. -/
namespace Talmud.SelfAuthorizedRepossessionAndShame
open Catalog

def paragraph1 : List String := ["אגביה", "איהו", "בחובו", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "הדרה", "וחד", "אמר", "לא", "הדרה"]
def paragraph2 : List String := ["מאן", "דאמר", "לא", "הדרה", "סבר", "האי", "זביני", "מעליא", "היא", "דהא", "מדעתא", "דנפשיה", "אגביה", "ומאן", "דאמר", "הדרה", "סבר", "לא", "זביני", "מעליא", "הוא", "והאי", "דאגביה", "מדעתיה", "ולא", "אתא", "לדינא", "מחמת", "כיסופא", "הוא", "דאגביה"]

def words : List String := paragraph1 ++ paragraph2
abbrev reversed (fullSale : Bool) := !fullSale
abbrev deemedSale (voluntary embarrassment : Bool) := voluntary && !embarrassment

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 5).take 2 = ["רב", "אחא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph1.drop 7).take 1 = ["ורבינא"]) else
  false

theorem textualCase  :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-aha» = true ∧
     (words.drop 3).take 5 = ["פליגי", "בה", "רב", "אחא", "ורבינא"] ∧
     (words.drop 24).take 4 = ["דהא", "מדעתא", "דנפשיה", "אגביה"]) ∧
    (reversed (deemedSale true false) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-aha» = true ∧
     (words.drop 42).take 4 = ["מחמת", "כיסופא", "הוא", "דאגביה"]) ∧
    (reversed (deemedSale true e) = e)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SelfAuthorizedRepossessionAndShame
