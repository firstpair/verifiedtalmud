import VerifiedTalmud.Catalog
/-! 48b:4. The first flag marks the shade of the ashera’s own height, the second the shade of its shade. It refers to the shade of its height; in the shade of its shade one may sit even at the outset. The first flag marks that he sat, the second that he passed beneath it. Even in the shade of its height, one who sat remains pure; passing beneath it is different. -/
namespace Talmud.ShadeOfTheTreesHeight
open Catalog

def words : List String := ["איכא", "דמתני", "לה", "אסיפא", "ואם", "ישב", "טהור", "פשיטא", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "לא", "נצרכא", "אלא", "לצל", "קומתה", "מכלל", "דלצל", "צילה", "אפילו", "לכתחלה", "ישב", "לא", "הא", "קמ\"ל", "דאפילו", "לצל", "קומתה", "אם", "ישב", "טהור:"]

abbrev mayInitiallySit (shadeOfHeight shadeOfShade : Bool) : Bool := shadeOfShade && !shadeOfHeight
abbrev pureAfter (sat passedBeneath : Bool) : Bool := sat && !passedBeneath

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 9).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["לא", "נצרכא", "אלא", "לצל", "קומתה"]) ∧
    (mayInitiallySit false true = true ∧ mayInitiallySit true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 6 = ["דאפילו", "לצל", "קומתה", "אם", "ישב", "טהור:"]) ∧
    (pureAfter true false = true ∧ pureAfter s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShadeOfTheTreesHeight
