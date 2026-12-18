import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:7:2. The flag says a fig shares the color of the one that fell in. This is the reason reported for Rabbi Eliezer. The fallen fig is black, so black figs share its color and white ones do not. -/
namespace Talmud.BlackFigsAmongWhite
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "אִיסִּי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "טַעֲמָא", "דְרִבִּי", "אֱלִיעֶזֶר", "תְּאֵינִים", "שְׁחוֹרוֹת", "שֶׁנָּפְלוּ", "לְתוֹךְ", "הַלְּבָנוֹת", "אוֹכֵל", "אֶת", "הַלְּבָנוֹת."]

abbrev mayEat (sameColorAsFallen : Bool) := !sameColorAsFallen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["אֱלִיעֶזֶר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 1).take 2 = ["רִבִּי", "אִיסִּי"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbi-assi» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 3 = ["אוֹכֵל", "אֶת", "הַלְּבָנוֹת."]) ∧
    (mayEat s = true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (participant «rabbi-assi» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 5 = ["תְּאֵינִים", "שְׁחוֹרוֹת", "שֶׁנָּפְלוּ", "לְתוֹךְ", "הַלְּבָנוֹת"]) ∧
    (mayEat true = false ∧ mayEat false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BlackFigsAmongWhite
