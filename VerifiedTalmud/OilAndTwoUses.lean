import VerifiedTalmud.Catalog
/-! 2:1:9. In Rabbi Elazar’s report in Rabbi Simai’s name, a use already forbidden for the living cannot illustrate the special exclusion for the dead. Once use for the living is permitted, the proposed example of anointing meets the test just when use for the dead is forbidden. -/
namespace Talmud.OilAndTwoUses
open Catalog

def words : List String := ["מְנַיִין", "שֶׁהוּא", "מְחוּוָר", "בַּעֲשֵׂה.", "רִבִּי", "לִעֶזֶר", "בְּשֵׁם", "רִבִּי", "סִימַיי", "לֹא", "נָתַתִּי", "מִמֶּנּוּ", "לְמֵת.", "מַה", "נָן", "קַיָימִין", "אִם", "לְהָבִיא", "לוֹ", "אָרוֹן", "וְתַכְרִיכִין", "דָּבָר", "שֶׁהוּא", "אָסוּר", "לַחַי", "לַחַי", "הוּא", "אָסוּר", "לֹא", "כָּל", "שֶׁכֵּן", "לָמֵת.", "אֵי", "זֶהוּ", "דָבָר", "שֶׁהוּא", "מוּתָּר", "לַחַי", "וְאָסוּר", "לָמֵת", "הֲוֵי", "אוֹמֵר", "זוֹ", "סִיכָה."]

def separates (living dead : Bool) := living && !dead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 2 = ["רִבִּי", "לִעֶזֶר"]) else
  if p = «rebbi-simai» then decide ((words.drop 7).take 2 = ["רִבִּי", "סִימַיי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 21).take 11 = ["דָּבָר", "שֶׁהוּא", "אָסוּר", "לַחַי", "לַחַי", "הוּא", "אָסוּר", "לֹא", "כָּל", "שֶׁכֵּן", "לָמֵת."] ∧
     (words.drop 32).take 8 = ["אֵי", "זֶהוּ", "דָבָר", "שֶׁהוּא", "מוּתָּר", "לַחַי", "וְאָסוּר", "לָמֵת"]) ∧
    (separates false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 32).take 12 = ["אֵי", "זֶהוּ", "דָבָר", "שֶׁהוּא", "מוּתָּר", "לַחַי", "וְאָסוּר", "לָמֵת", "הֲוֵי", "אוֹמֵר", "זוֹ", "סִיכָה."]) ∧
    (separates true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OilAndTwoUses
