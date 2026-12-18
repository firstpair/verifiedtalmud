import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14a:1–2. The first flag marks winnowing on the fingers only, the second blowing with one hand and full force. Holding them on the fingers is an alteration, so it is permitted. In the West they mocked the first explanation; Rabbi Elazar permits blowing with one hand and full force. He is the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.WinnowingWithOneHand
open Catalog

def paragraph1 : List String := ["מקשרי", "אצבעותיו", "ולמעלה"]
def paragraph2 : List String := ["מחכו", "עלה", "במערבא", "כיון", "דמשני", "אפילו", "בכולה", "ידא", "נמי", "אלא", "א\"ר", "אלעזר", "מנפח", "בידו", "אחת", "ובכל", "כחו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev allowed (fingersOnly oneHandFullForce : Bool) : Bool := fingersOnly || oneHandFullForce

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 14).take 1 = ["אלעזר"]) else
  false

def attribution15 : List String := ["כיצד", "מנפח", "אמר", "רב", "אדא", "בר", "אהבה", "אמר", "רב", "מנפח"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution15.drop 3).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rav» then decide ((attribution15.drop 7).take 3 = ["אמר", "רב", "מנפח"]) else
  false

theorem textualCase  :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rav» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 3 = ["מקשרי", "אצבעותיו", "ולמעלה"]) ∧
    (allowed true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rav» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 3 = ["מנפח", "בידו", "אחת"]) ∧
    (allowed false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WinnowingWithOneHand
