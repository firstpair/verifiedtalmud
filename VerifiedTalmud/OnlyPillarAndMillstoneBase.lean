import VerifiedTalmud.Catalog
/-! 89a:9–10. The second flag marks an object for which a person fixes a place. Movable utensils lack it. Rabbi Meir, whose decree this is, is abbreviated in the text. A pillar and the base of a millstone have a fixed place, and the decree is limited to such things. -/
namespace Talmud.OnlyPillarAndMillstoneBase
open Catalog

def paragraph9 : List String := ["סבור", "מינה", "אפילו", "מכתשת", "ואפילו", "גיגית"]
def paragraph10 : List String := ["אמר", "להו", "אביי", "הכי", "אמר", "מר", "לא", "אמר", "ר\"מ", "אלא", "עמוד", "ואמת", "הריחים", "הואיל", "ואדם", "קובע", "להן", "מקום"]

def words : List String := paragraph9 ++ paragraph10
abbrev decreeApplies (tenHigh fixedPlace : Bool) := tenHigh && fixedPlace

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 1 = ["אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["סבור", "מינה", "אפילו", "מכתשת", "ואפילו", "גיגית"]) ∧
    (decreeApplies t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 5 = ["הואיל", "ואדם", "קובע", "להן", "מקום"]) ∧
    (decreeApplies true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OnlyPillarAndMillstoneBase
