import VerifiedTalmud.Catalog
/-! 38b:12–14. The first flag marks blood received in a vessel (not spurting from the neck), the second blood already placed on the altar (spattered from the corner or the base). Rav Pappa infers from the mishna that blood still fit to be placed requires laundering, while blood from the neck or already placed does not. The first flag marks Rabbi Nehemya’s view (otherwise the Rabbis’), the second that the blood is the remainder poured at the base. Rabbi Nehemya holds one liable even for the remainder; the Rabbis are modeled as exempting it, while blood of the placements themselves makes one liable on both views. -/
namespace Talmud.SprayedBloodAndTheRemainder
open Catalog

def paragraph12 : List String := ["אמר", "רב", "פפא", "מנא", "אמינא", "לה", "דתנן", "ניתז", "מן", "הצואר", "על", "הבגד", "אינו", "טעון", "כיבוס", "מן", "הקרן", "ומן", "היסוד", "אינו", "טעון", "כיבוס", "הא", "מן", "הראוי", "לקרן", "טעון", "כיבוס"]
def paragraph13 : List String := ["וליטעמיך", "מן", "היסוד", "אינו", "טעון", "כיבוס", "הא", "מן", "הראוי", "ליסוד", "טעון", "כיבוס", "(ויקרא", "ו,", "כ)", "אשר", "יזה", "כתיב", "פרט", "לזה", "שכבר", "הוזה"]
def paragraph14 : List String := ["הא", "מני", "רבי", "נחמיה", "דתנן", "רבי", "נחמיה", "אומר", "שירי", "הדם", "שהקריבן", "בחוץ", "חייב"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev needsLaundering (receivedInVessel alreadyPlaced : Bool) := receivedInVessel && !alreadyPlaced
abbrev liableOutside (nehemya remainder : Bool) := !remainder || nehemya

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 52).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 7).take 8 = ["ניתז", "מן", "הצואר", "על", "הבגד", "אינו", "טעון", "כיבוס"]) ∧
    (needsLaundering false p = false ∧ needsLaundering true true = false ∧ needsLaundering true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 55).take 8 = ["רבי", "נחמיה", "אומר", "שירי", "הדם", "שהקריבן", "בחוץ", "חייב"]) ∧
    (liableOutside true true = true ∧ liableOutside false true = false ∧ liableOutside n false = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SprayedBloodAndTheRemainder
