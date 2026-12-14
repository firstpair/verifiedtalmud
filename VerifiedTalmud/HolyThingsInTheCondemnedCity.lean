import VerifiedTalmud.Catalog
/-! 112b:1. The flags mark property consecrated for the altar and for Temple upkeep. Animals consecrated for the altar are left to die; property consecrated for upkeep is redeemed. The flags mark that the animal belongs to the city and that it is a firstborn or tithe animal. ר"ש in a baraita is taken as Rabbi Shimon bar Yoḥai. He excludes the firstborn and the tithe, which belong to Heaven. -/
namespace Talmud.HolyThingsInTheCondemnedCity
open Catalog

def words : List String := ["וההקדשות", "שבה", "יפדו", "כו':", "ת\"ר", "היו", "בה", "(קדשי)", "קדשים", "קדשי", "מזבח", "ימותו", "קדשי", "בדק", "הבית", "יפדו", "ותרומות", "ירקבו", "ומעשר", "שני", "וכתבי", "הקדש", "יגנזו", "ר\"ש", "אומר", "בהמתה", "ולא", "בהמת", "בכור", "ומעשר", "שללה", "פרט", "לכסף", "הקדש", "וכסף", "מעשר"]

abbrev redeemed (forAltar forUpkeep : Bool) : Bool := forUpkeep && !forAltar
abbrev burned (cityOwned firstbornOrTithe : Bool) : Bool := cityOwned && !firstbornOrTithe

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 3 = ["ר\"ש", "אומר", "בהמתה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 7 = ["קדשי", "מזבח", "ימותו", "קדשי", "בדק", "הבית", "יפדו"]) ∧
    (redeemed true u = false ∧ redeemed false true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 5 = ["בהמתה", "ולא", "בהמת", "בכור", "ומעשר"]) ∧
    (burned true true = false ∧ burned true false = true ∧ burned false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HolyThingsInTheCondemnedCity
