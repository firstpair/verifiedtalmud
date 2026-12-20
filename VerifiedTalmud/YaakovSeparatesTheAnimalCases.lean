import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34a:13. Restrict the examples to limbs of a nonkosher domestic animal and a permitted wild animal. Record breach of a positive command and lashes separately, using the aligned explanation of the agreed case. Hold the wild animal case fixed. One teacher finds a breach of a positive command and the other finds no breach, with neither imposing lashes here. -/
namespace Talmud.YaakovSeparatesTheAnimalCases
open Catalog

def words : List String := ["א\"ל", "רבי", "יעקב", "לרבי", "ירמיה", "בר", "תחליפא", "אסברא", "לך", "באברי", "בהמה", "טמאה", "דכולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "בחיה", "והכי", "איתמר", "רבי", "יוחנן", "אמר", "עובר", "בעשה", "ריש", "לקיש", "אמר", "אינו", "עובר", "בולא", "כלום"]


def breach (yohanan wild : Bool) := !wild || yohanan
def verdict (yohanan wild : Bool) := (breach yohanan wild,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-zevachim-34a» then decide ((words.drop 1).take 2 = ["רבי", "יעקב"]) else
  if p = «rav-yirmeyah-b-tahlifa» then decide ((words.drop 3).take 4 = ["לרבי", "ירמיה", "בר", "תחליפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 2 = ["ריש", "לקיש"]) else
  false

theorem boundsOfDispute (w : Bool) :
    (inPassage «rabbi-yaakov-zevachim-34a» = true ∧
     inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 8 = ["רבי", "יעקב", "לרבי", "ירמיה", "בר", "תחליפא", "אסברא", "לך"] ∧
     (words.drop 9).take 10 = ["באברי", "בהמה", "טמאה", "דכולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "בחיה"] ∧
     (words.drop 21).take 12 = ["רבי", "יוחנן", "אמר", "עובר", "בעשה", "ריש", "לקיש", "אמר", "אינו", "עובר", "בולא", "כלום"]) ∧
    (verdict true w ≠ verdict false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem thePenaltyAlone (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 12 = ["רבי", "יוחנן", "אמר", "עובר", "בעשה", "ריש", "לקיש", "אמר", "אינו", "עובר", "בולא", "כלום"]) ∧
    ((verdict y true).2 = (verdict (!y) true).2 ∧ (verdict y true).1 ≠ (verdict (!y) true).1) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.YaakovSeparatesTheAnimalCases
