import VerifiedTalmud.Catalog
/-! 158b:3. The first flag marks that the order of death is unknown, the second Rabbi Akiva’s view. Both agree the estate is divided. He holds the property stays with its presumptive owners, and Ben Azzai objects that he divides what was agreed. -/
namespace Talmud.HouseFellOnSonAndMother
open Catalog

def words : List String := ["מתני׳", "נפל", "הבית", "עליו", "ועל", "אמו", "אלו", "ואלו", "מודין", "שיחלוקו", "אמר", "ר\"ע", "מודה", "אני", "בזו", "שהנכסים", "בחזקתן", "אמר", "לו", "בן", "עזאי", "על", "חלוקין", "אנו", "מצטערין", "אלא", "שבאת", "לחלק", "עלינו", "את", "השוין:"]

abbrev split (uncertainOrder akivaView : Bool) : Bool := uncertainOrder && !akivaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 11).take 1 = ["ר\"ע"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 20).take 1 = ["עזאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 6).take 4 = ["אלו", "ואלו", "מודין", "שיחלוקו"]) ∧
    (split true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 12).take 5 = ["מודה", "אני", "בזו", "שהנכסים", "בחזקתן"]) ∧
    (split true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseFellOnSonAndMother
