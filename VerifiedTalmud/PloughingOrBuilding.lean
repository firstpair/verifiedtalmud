import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10:1:9. Example 1 is ploughing, work that stops because of the Sabbatical year; example 2 is building, work that stops of itself. The first flag marks work that stops in the Sabbatical year. -/
namespace Talmud.PloughingOrBuilding
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "אָמַר", "בְּגִין", "חֲרִישָׁה.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "בְּגִין", "בִּנְיָין.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "כָּל", "מְלָאכָה", "שֶׁהִיא", "פּוֹסֶקֶת", "בַּשְּׁבִיעִית.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כָּל", "מְלָאכָה", "שֶׁהִיא", "פּוֹסֶקֶת", "מֵאֵילֶיהָ.", "מַה", "רִבִּי", "יוֹסֵי", "כְּרִבִּי", "יוּדָה", "דְּרִבִּי", "[יוֹסֵי]", "אוֹמֵר", "כָּל", "מְלָאכָה", "שֶׁהִיא", "פּוֹסֶקֶת", "בַּשְּׁבִיעִית", "מְשַׁמֶּטֶת", "וּשֶׁאֵינָהּ", "פּוֹסֶקֶת", "בַּשְּׁבִיעִית", "אֵינָהּ", "מְשַׁמֶּטֶת.", "וְלֹא", "רִבִּי", "יוֹסֵי", "כְרִבִּי", "יוּדָה", "אַף", "עַל", "גַּב", "דְּרִבִּי", "יוּדָה", "אָמַר", "אֵין", "דֶּרֶךְ", "הַשּׁוּלְחָנִי", "לִהְיוֹת", "נוֹתֵן", "אִיסָּר", "עַד", "שֶׁיִּטּוֹל", "דֵּינָר", "מוֹדֶי", "הוּא", "בִּשְׂכַר", "שָׂכִיר", "שֶׁאֵינוֹ", "אֶלָּא", "בְּסוֹף."]

abbrev exampleOf (p : Person) : Nat := if p = «rabbi-yochanan-b-napacha» then 1 else if p = «rabbi-shimon-b-lakish» then 2 else 0
abbrev remitted (workStopsInSabbatical wageDue : Bool) := workStopsInSabbatical && wageDue

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 5 = ["רִבִּי", "יוֹחָנָן", "אָמַר", "בְּגִין", "חֲרִישָׁה."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 7 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "בְּגִין", "בִּנְיָין."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 3 = ["מַה", "רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 59).take 3 = ["דְּרִבִּי", "יוּדָה", "אָמַר"]) else
  false

theorem textualCase  :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 7 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "בְּגִין", "בִּנְיָין."]) ∧
    (exampleOf «rabbi-yochanan-b-napacha» = 1 ∧ exampleOf «rabbi-shimon-b-lakish» = 2 ∧ exampleOf «rabbi-yochanan-b-napacha» ≠ exampleOf «rabbi-shimon-b-lakish»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 40).take 6 = ["כָּל", "מְלָאכָה", "שֶׁהִיא", "פּוֹסֶקֶת", "בַּשְּׁבִיעִית", "מְשַׁמֶּטֶת"]) ∧
    (remitted s true = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PloughingOrBuilding
