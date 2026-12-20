import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5a:22. Connect Ravina’s closing allusion to the call to withdraw reported from Rabbi Abbahu and Rabbi Uzziel, grandson of Rabbi Uzziel the Great. Count the grandfather as a named relation only. Assume either signal reaches the traveler. Relate the path to Rav Pappa and Rav Ḥinnana’s readings of Isaiah. In a model with one avoidable hazard, marking it prevents contact only if the traveler turns aside on learning of it. -/
namespace Talmud.PathsAndWarningsToPassersby
open Catalog

def words : List String := ["רבינא", "אמר", "(תהלים", "נ,", "כג)", "ושם", "דרך", "אראנו", "בישע", "אלהים"]
def context5ap16 : List String := ["רבי", "אבהו", "אמר", "מהכא", "(ויקרא", "יג,", "מה)", "וטמא", "טמא", "יקרא", "טומאה", "קוראה", "לו", "ואומרת", "לו", "פרוש", "וכן", "אמר", "רבי", "עוזיאל", "בר", "בריה", "דרבי", "עוזיאל", "רבה", "טומאה", "קוראה", "לו", "ואומרת", "לו", "פרוש"]
def context5ap20 : List String := ["רב", "חיננא", "אמר", "הרימו", "מכשול", "מדרך", "עמי", "ר'", "יהושע", "בריה", "דרב", "אידי", "אמר", "(שמות", "יח,", "כ)", "והודעת", "להם", "את", "הדרך", "(אשר)", "ילכו", "בה"]
def context5ap19 : List String := ["אביי", "אמר", "מהכא", "(ויקרא", "יט,", "יד)", "ולפני", "עור", "לא", "תתן", "מכשול", "רב", "פפא", "אמר", "(ישעיהו", "נז,", "יד)", "ואמר", "סלו", "סלו", "פנו", "דרך"]
def context5ap13 : List String := ["מציינין", "את", "הקברות:", "אמר", "ר\"ש", "בן", "פזי", "רמז", "לציון", "קברות", "מן", "התורה", "מנין", "תלמוד", "לומר", "(יחזקאל", "לט,", "טו)", "וראה", "עצם", "אדם", "ובנה", "אצלו", "ציון"]


def avoids (hazard learns turnsAside : Bool) :=
  !hazard || (learns && turnsAside)
def learnsThrough (marker callOut : Bool) := marker || callOut

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «rabbi-uzziel-the-great» then decide ((context5ap16.drop 22).take 3 = ["דרבי", "עוזיאל", "רבה"]) else
  if p = «rabbi-uzziel-grandson» then decide ((context5ap16.drop 18).take 4 = ["רבי", "עוזיאל", "בר", "בריה"]) else
  if p = «rabbi-abahu» then decide ((context5ap16.drop 0).take 2 = ["רבי", "אבהו"]) else
  if p = «rav-hinnana-moed-katan» then decide ((context5ap20.drop 0).take 2 = ["רב", "חיננא"]) else
  if p = «rav-pappa» then decide ((context5ap19.drop 11).take 2 = ["רב", "פפא"]) else
  false

theorem notice (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-uzziel-grandson» = true ∧
     inPassage «rabbi-uzziel-the-great» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (context5ap13.drop 7).take 6 = ["רמז", "לציון", "קברות", "מן", "התורה", "מנין"] ∧
     (words.drop 5).take 5 = ["ושם", "דרך", "אראנו", "בישע", "אלהים"]) ∧
    (learnsThrough true c ≠ learnsThrough false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem response (h t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-hinnana-moed-katan» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 2 = ["רבינא", "אמר"] ∧
     (words.drop 5).take 2 = ["ושם", "דרך"]) ∧
    (avoids h true t ≠ avoids h false t ↔ h = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.PathsAndWarningsToPassersby
