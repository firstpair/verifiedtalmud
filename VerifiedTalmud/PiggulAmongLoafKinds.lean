import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14b:4. Rav Taḥlifa of the West is linked to the catalog’s Rav Taḥlifa bar Ma’arava. Offering 1 is the loaves of a thanks offering and 2 the baked meal offering; any other number stands for an offering the teaching does not mention. -/
namespace Talmud.PiggulAmongLoafKinds
open Catalog

def words : List String := ["בעי", "רבי", "יוחנן", "פיגל", "בלחמי", "תודה", "מהו", "במנחת", "מאפה", "מהו", "תנא", "ליה", "רב", "תחליפא", "ממערבא", "וכן", "אתה", "אומר", "בלחמי", "תודה", "וכן", "אתה", "אומר", "במנחת", "מאפה"]

abbrev answeredBy (p : Person) : Option Person := if p = «rabbi-yochanan-b-napacha» then some «rav-tahlifa-b-maarava» else none
abbrev spreads (offering : Nat) (oneKindIntended : Bool) := oneKindIntended && (offering == 1 || offering == 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rav-tahlifa-b-maarava» then decide ((words.drop 13).take 2 = ["תחליפא", "ממערבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-tahlifa-b-maarava» = true ∧
     (words.drop 10).take 5 = ["תנא", "ליה", "רב", "תחליפא", "ממערבא"]) ∧
    (answeredBy «rabbi-yochanan-b-napacha» = some «rav-tahlifa-b-maarava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-tahlifa-b-maarava» = true ∧
     (words.drop 15).take 10 = ["וכן", "אתה", "אומר", "בלחמי", "תודה", "וכן", "אתה", "אומר", "במנחת", "מאפה"]) ∧
    (spreads 1 k = k ∧ spreads 2 k = k ∧ spreads 3 k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PiggulAmongLoafKinds
