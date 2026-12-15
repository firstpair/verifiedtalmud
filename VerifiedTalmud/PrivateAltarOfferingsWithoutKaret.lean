import VerifiedTalmud.Catalog
/-! 51b:7–8. The first flag marks consecration while private altars were permitted, the second sacrifice after they were forbidden. Such a person is not liable to karet; karet applies only to animals consecrated after the prohibition. Rava reads the verse twice: “they shall not sacrifice” and “no more”, giving two prohibitions. -/
namespace Talmud.PrivateAltarOfferingsWithoutKaret
open Catalog

def paragraph7 : List String := ["יכול", "יהא", "ענוש", "כרת", "ת\"ל", "(ויקרא", "יז,", "ז)", "חקת", "עולם", "תהיה", "זאת", "להם", "זאת", "להם", "ולא", "אחרת", "להם"]
def paragraph8 : List String := ["אמר", "רבא", "קרי", "ביה", "ולא", "יזבחו", "וקרי", "ביה", "ולא", "עוד:"]

def words : List String := paragraph7 ++ paragraph8
abbrev karet (consecratedWhenPermitted offeredWhenForbidden : Bool) : Bool := !consecratedWhenPermitted && offeredWhenForbidden
abbrev prohibitions (readSlaughter readNoMore : Bool) : Nat := (if readSlaughter then 1 else 0) + (if readNoMore then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 18).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["זאת", "להם", "ולא", "אחרת", "להם"]) ∧
    (karet true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 7 = ["קרי", "ביה", "ולא", "יזבחו", "וקרי", "ביה", "ולא"]) ∧
    (n = prohibitions true true → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

end Talmud.PrivateAltarOfferingsWithoutKaret
