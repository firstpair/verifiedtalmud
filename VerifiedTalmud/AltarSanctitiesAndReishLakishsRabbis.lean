import VerifiedTalmud.Catalog
/-! 33a:20. The flags mark an animal consecrated for the altar and the Rabbis’ view as Reish Lakish reports it. On that view altar animals were not included in standing and valuation; other consecrated animals were. Reish Lakish is written ר"ל, the standard abbreviation of his name. The baraita teaches altar animals among those that need standing and valuation; on Reish Lakish’s reading of the Rabbis that can hold only if the Rabbis’ view is not applied, which is the difficulty Rabbi Yirmeya puts to Rabbi Zeira. -/
namespace Talmud.AltarSanctitiesAndReishLakishsRabbis
open Catalog

def words : List String := ["א\"ל", "ר'", "ירמיה", "לרבי", "זירא", "לר\"ל", "דאמר", "לרבנן", "קדשי", "מזבח", "לא", "היו", "בכלל", "העמדה", "והערכה", "וקתני", "קדשי", "מזבח"]

abbrev standsForValuation (altarConsecrated rabbisView : Bool) : Bool := !(altarConsecrated && rabbisView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["ר'", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["לרבי", "זירא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["לר\"ל", "דאמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 7 = ["קדשי", "מזבח", "לא", "היו", "בכלל", "העמדה", "והערכה"]) ∧
    (standsForValuation true true = false ∧ standsForValuation false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 3 = ["וקתני", "קדשי", "מזבח"]) ∧
    (∀ r : Bool, standsForValuation true r = true → r = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AltarSanctitiesAndReishLakishsRabbis
