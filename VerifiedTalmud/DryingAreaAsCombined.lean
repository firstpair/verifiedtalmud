import VerifiedTalmud.Catalog
/-! 3:1:8. Rabbi Isaac treats the drying area as combination. Picking one at a time therefore leaves only the location to determine the result here. The location changes the modeled outcome only if actual combination has not already taken place. -/
namespace Talmud.DryingAreaAsCombined
open Catalog

def words : List String := ["נִיחָא", "לֹא", "מִן", "הַסַּל", "וְלֹא", "מִן", "הַקּוּפָּה", "וְלֹא", "מִן", "הַמּוּקְצֶה", "כְּמַה", "דְּתֵימַר", "תַּמָּן", "מְלַקֵּט", "אַחַת", "אַחַת", "וְאוֹכֵל", "וְאִם", "צֵירַף", "חַיָיב.", "וֶאֱמוֹר", "אוּף", "הָכָא", "כֵּן.", "אָמַר", "רִבִּי", "יִצְחָק", "מוּקְצֶה", "עָשׂוּ", "אוֹתוֹ", "כִמְצוּרָף."]

def combined (gathered drying : Bool) := gathered || drying

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 25).take 2 = ["רִבִּי", "יִצְחָק"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 13).take 7 = ["מְלַקֵּט", "אַחַת", "אַחַת", "וְאוֹכֵל", "וְאִם", "צֵירַף", "חַיָיב."] ∧
     (words.drop 27).take 4 = ["מוּקְצֶה", "עָשׂוּ", "אוֹתוֹ", "כִמְצוּרָף."]) ∧
    (combined false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 27).take 4 = ["מוּקְצֶה", "עָשׂוּ", "אוֹתוֹ", "כִמְצוּרָף."]) ∧
    (combined g true ≠ combined g false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.DryingAreaAsCombined
