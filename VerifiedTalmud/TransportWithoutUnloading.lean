import VerifiedTalmud.Catalog
/-! 3:1:3. The flags say whether it is the Sabbatical year, whether the partner is a Gentile or Samaritan, and whether he unloads the boxes. Only unloading is excluded, so transport is permitted. -/
namespace Talmud.TransportWithoutUnloading
open Catalog

def words : List String := ["בְּאִיסּוּר", "שְׁנֵי", "פְרָקִים", "מַהוּ", "שֶׁיְּהֵא", "מוּתָּר", "לַעֲשׂוֹת", "כְּסֶדֶר", "הַזֶּה.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "מוֹכְרִין", "וּמוֹצִיאִין", "זְבָלִים", "עִם", "הָעוֹשִׂין", "שְׁבִיעִית", "עַד", "רֹאשׁ", "הַשָּׁנָה.", "עִם", "הַגּוֹי", "וְעִם", "הַכּוּתִי", "אֲפִילוּ", "בִּשְׁבִיעִית", "וּבִלְבַד", "שֶׁלֹּא", "יִפְרוֹק", "אֶת", "הַמַּשְׁפֵּלוֹת.", "לֹא", "אָמַר", "אֶלָּא", "וּבִלְבַד", "שֶׁלֹּא", "יִפְרוֹק", "אֶת", "הַמַּשְׁפֵּלוֹת.", "הָא", "לָצֵאת", "מוֹצִיא", "הָדָא", "אָמְרָה", "שֶׁהוּא", "מוּתָּר.", "וְאִין", "תֵּימַר", "שֶׁהוּא", "אָסוּר", "יְהֵא", "אָסוּר", "מִלְּהוֹצִיא."]

abbrev allowed2201 (sabbatical gentile unloads : Bool) := !unloads && (!sabbatical || gentile)

theorem textualCase (g u : Bool) :
    ((words.drop 21).take 11 = ["עִם", "הַגּוֹי", "וְעִם", "הַכּוּתִי", "אֲפִילוּ", "בִּשְׁבִיעִית", "וּבִלְבַד", "שֶׁלֹּא", "יִפְרוֹק", "אֶת", "הַמַּשְׁפֵּלוֹת."]) ∧
    (allowed2201 true g u = true ↔ g = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases u <;> decide

theorem consequence  :
    ((words.drop 40).take 7 = ["הָא", "לָצֵאת", "מוֹצִיא", "הָדָא", "אָמְרָה", "שֶׁהוּא", "מוּתָּר."]) ∧
    (allowed2201 true true false = true ∧ allowed2201 true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TransportWithoutUnloading
