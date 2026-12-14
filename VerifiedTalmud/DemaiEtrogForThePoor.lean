import VerifiedTalmud.Catalog
/-! 35b:8–9. The first flag marks Beit Hillel’s view, the second that the owner could renounce his property and become poor. Since he could renounce his property and be a pauper, for whom demai is fit, the etrog counts as “yours” now too. The flag marks Beit Hillel’s view. Rav Huna taught that Beit Shammai say one may not feed the poor and guests demai, while Beit Hillel say one may; a pauper may not eat demai for Beit Shammai. -/
namespace Talmud.DemaiEtrogForThePoor
open Catalog

def paragraph8 : List String := ["ושל", "דמאי", "מ\"ט", "דבית", "הלל", "כיון", "דאי", "בעי", "מפקר", "להו", "לנכסיה", "והוי", "עני", "וחזי", "ליה", "השתא", "נמי", "לכם", "קרינא", "ביה", "דתנן", "מאכילין", "את", "העניים", "דמאי", "ואת", "אכסניא", "דמאי"]
def paragraph9 : List String := ["וב\"ש", "עני", "לא", "אכיל", "דמאי", "דתנן", "(אין)", "מאכילין", "העניים", "דמאי", "ואת", "האכסנאי'", "דמאי", "ואמר", "רב", "הונא", "תנא", "ב\"ש", "אומרים", "אין", "מאכילין", "את", "העניים", "ואת", "האכסנאים", "דמאי", "וב\"ה", "אומרים", "מאכילין", "את", "העניים", "דמאי", "ואת", "האכסנאים", "דמאי:"]

def words : List String := paragraph8 ++ paragraph9
abbrev demaiEtrogFit (hillelView canRenounce : Bool) := hillelView && canRenounce
abbrev feedPoorDemai (hillelView : Bool) := hillelView

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 41).take 3 = ["ואמר", "רב", "הונא"]) else
  false

theorem textualCase (r h : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 6 = ["כיון", "דאי", "בעי", "מפקר", "להו", "לנכסיה"]) ∧
    (demaiEtrogFit true true = true ∧ demaiEtrogFit false r = false ∧ demaiEtrogFit h false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 41).take 4 = ["ואמר", "רב", "הונא", "תנא"]) ∧
    (feedPoorDemai true = true ∧ feedPoorDemai false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DemaiEtrogForThePoor
