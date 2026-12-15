import VerifiedTalmud.Catalog
/-! 85a:11–12. The first flag marks that the wound may be bandaged, the second excessive bandaging. On the first explanation the Rabbis hold a wound may be bandaged, so its consequences are his; Rabbi Yehuda holds it may not. The first flag marks that the wound may be bandaged, the second excessive bandaging. All agree a wound may be bandaged but not excessively, so he is liable for ordinary bandaging and not for excess. Rabbi Yehuda of the baraita is Rabbi Yehuda bar Ilai. -/
namespace Talmud.BandagedWoundAndExcessBandaging
open Catalog

def paragraph11 : List String := ["רבנן", "סברי", "מכה", "ניתנה", "לאגד", "ורבי", "יהודה", "סבר", "מכה", "לא", "ניתנה", "לאגד", "ריפוי", "דתנא", "ביה", "קרא", "מיחייב", "שבת", "דלא", "תנא", "ביה", "קרא", "לא", "מיחייב"]
def paragraph12 : List String := ["ואמינא", "להו", "אנא", "אי", "מכה", "לא", "ניתנה", "לאגד", "ריפוי", "נמי", "לא", "מיחייב", "אלא", "דכולי", "עלמא", "מכה", "ניתנה", "לאגד", "ולא", "ניתנה", "לאגד", "יתירה"]

def words : List String := paragraph11 ++ paragraph12
abbrev liableFor (bandageAllowed excessive : Bool) : Bool := bandageAllowed && !excessive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 3 = ["ורבי", "יהודה", "סבר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["רבנן", "סברי", "מכה", "ניתנה", "לאגד"]) ∧
    (liableFor true false = true ∧ liableFor false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 10 = ["אלא", "דכולי", "עלמא", "מכה", "ניתנה", "לאגד", "ולא", "ניתנה", "לאגד", "יתירה"]) ∧
    (liableFor true true = false ∧ liableFor true false = true ∧ liableFor false x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BandagedWoundAndExcessBandaging
