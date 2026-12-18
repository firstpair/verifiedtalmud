import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 97b:2–3. Let p be the permitted volume and f the forbidden volume in one unit. Ravina forbids. Rav Aḥa bar Rav Ashi permits and the reported father makes a second permitting voice. -/
namespace Talmud.ExilarchThighsRuling
open Catalog

def paragraph2 : List String := ["ומין", "במינו", "דליכא", "למיקם", "אטעמא", "אי", "נמי", "מין", "בשאינו", "מינו", "דאיסורא", "דליכא", "קפילא", "בששים"]
def paragraph3 : List String := ["הנהו", "אטמהתא", "דאימליחו", "בי", "ריש", "גלותא", "בגידא", "נשיא", "רבינא", "אסר", "רב", "אחא", "בר", "רב", "אשי", "שרי", "אתו", "שיילוה", "למר", "בר", "רב", "אשי", "אמר", "להו", "אבא", "שרי"]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 22).take 1 = ["רבינא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 32).take 4 = ["למר", "בר", "רב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rav-ashi» then decide ((paragraph3.drop 10).take 5 = ["רב", "אחא", "בר", "רב", "אשי"]) else
  false

theorem textualCase (f p : Nat) :
    (participant «rav-aha-b-rav-ashi» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 10).take 4 = ["דאיסורא", "דליכא", "קפילא", "בששים"]) ∧
    (60 * f ≤ p → 0 < f → f < p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (forbid allow : Nat) :
    (participant «rav-aha-b-rav-ashi» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 22).take 8 = ["רבינא", "אסר", "רב", "אחא", "בר", "רב", "אשי", "שרי"] ∧
     (words.drop 38).take 2 = ["אבא", "שרי"]) ∧
    (forbid = 1 → allow = 2 → forbid < allow ∧ forbid + allow = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ExilarchThighsRuling
