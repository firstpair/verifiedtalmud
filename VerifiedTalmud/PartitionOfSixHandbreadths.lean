import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3a:22–24. Height is in cubits, thickness in handbreadths. A chiseled wall needs five handbreadths for every four cubits; the partition of six handbreadths had an extra handbreadth and so stood up to thirty cubits. The Second Temple was taller than thirty cubits (from “greater shall be the glory of this latter house”, explained by Rav and Shmuel, or Rabbi Yoḥanan and Rabbi Elazar, as alternative attributions; ר״א is read as Rabbi Elazar with the English, as he is paired with Rabbi Yoḥanan). -/
namespace Talmud.PartitionOfSixHandbreadths
open Catalog

def paragraph22 : List String := ["למימרא", "דבגזית", "דכל", "ד'", "אמות", "גובה", "אי", "הוי", "פותיא", "חמשא", "קאי", "אי", "לא", "לא", "קאי", "והא", "אמה", "טרקסין", "דהואי", "גבוה", "תלתין", "אמהתא", "ולא", "הוה", "פותיא", "אלא", "שית", "פושכי", "וקם", "כיון", "דאיכא", "טפח", "יתירא", "קאי"]
def paragraph23 : List String := ["ובמקדש", "שני", "מ\"ט", "לא", "עבוד", "אמה", "טרקסין", "כי", "קאי", "בתלתין", "קאי", "טפי", "לא", "קאי"]
def paragraph24 : List String := ["ומנלן", "דהוה", "גבוה", "טפי", "דכתיב", "(חגי", "ב,", "ט)", "גדול", "יהיה", "כבוד", "הבית", "הזה", "האחרון", "מן", "הראשון", "רב", "ושמואל", "ואמרי", "לה", "ר'", "יוחנן", "ור\"א", "חד", "אמר", "בבנין", "וחד", "אמר"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev stands (height thickness : Nat) : Bool := decide (thickness * 4 ≥ height * 5) || (decide (thickness ≥ 6) && decide (height ≤ 30))

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 64).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 65).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 69).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 70).take 1 = ["ור\"א"]) else
  false


def participant (p : Person) : Bool :=
  if p = «haggai» then decide ((paragraph24.drop 5).take 1 = ["(חגי"]) else
  false

theorem textualCase  :
    (participant «haggai» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 26).take 3 = ["שית", "פושכי", "וקם"]) ∧
    (stands 30 6 = true ∧ stands 8 5 = false ∧ stands 4 5 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «haggai» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 41).take 7 = ["כי", "קאי", "בתלתין", "קאי", "טפי", "לא", "קאי"]) ∧
    (stands 31 6 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartitionOfSixHandbreadths
