import VerifiedTalmud.Catalog
/-! 35a:8–9. Rava says the mishna speaks of an unwitting act. The first flag marks an act carrying the death penalty had it been deliberate, the second an unwitting act; following the school of Ḥizkiyya, he is exempt from payment either way. Just as one who strikes an animal pays whether unwittingly or deliberately, one who strikes a person is exempt from payment either way; without a capital offense there is no exemption. -/
namespace Talmud.KillingUnwittinglyAndPayment
open Catalog

def paragraph8 : List String := ["רבא", "אמר", "מתניתין", "בשוגג"]
def paragraph9 : List String := ["וכדתנא", "דבי", "חזקיה", "דתנא", "דבי", "חזקיה", "(ויקרא", "כד,", "כא)", "מכה", "אדם", "ומכה", "בהמה"]

def words : List String := paragraph8 ++ paragraph9
abbrev exempt (capitalOffense unwitting : Bool) : Bool := capitalOffense

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 2 = ["מתניתין", "בשוגג"]) ∧
    (exempt true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["מכה", "אדם", "ומכה", "בהמה"]) ∧
    (exempt false true = false ∧ exempt false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KillingUnwittinglyAndPayment
