import VerifiedTalmud.Catalog
/-! 13b:4. A false flag selects the first tradition and a true flag the one introduced by “some say.” The catalog treats Rabbi Neḥemya and Rabbi Elazar ben Arakh as distinct people. The text leaves the choice open. -/
namespace Talmud.NehoraiRealName
open Catalog

def words : List String := ["תנא", "לא", "ר\"מ", "שמו", "אלא", "רבי", "נהוראי", "שמו", "ולמה", "נקרא", "שמו", "ר\"מ", "שהוא", "מאיר", "עיני", "חכמים", "בהלכה", "ולא", "נהוראי", "שמו", "אלא", "רבי", "נחמיה", "שמו", "ואמרי", "לה", "רבי", "אלעזר", "בן", "ערך", "שמו", "ולמה", "נקרא", "שמו", "נהוראי", "שמנהיר", "עיני", "חכמים", "בהלכה"]

abbrev realName (alternative : Bool) : Person := if alternative then «rabbi-elazar-b-arakh» else «rabbi-nehemiyah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehorai» then decide ((words.drop 6).take 1 = ["נהוראי"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 22).take 1 = ["נחמיה"]) else
  if p = «rabbi-elazar-b-arakh» then decide ((words.drop 27).take 3 = ["אלעזר", "בן", "ערך"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehorai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-elazar-b-arakh» = true ∧
     (words.drop 17).take 7 = ["ולא", "נהוראי", "שמו", "אלא", "רבי", "נחמיה", "שמו"]) ∧
    (realName false = «rabbi-nehemiyah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-nehorai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-elazar-b-arakh» = true ∧
     (words.drop 24).take 7 = ["ואמרי", "לה", "רבי", "אלעזר", "בן", "ערך", "שמו"]) ∧
    (realName true = «rabbi-elazar-b-arakh» ∧ realName true ≠ realName false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NehoraiRealName
