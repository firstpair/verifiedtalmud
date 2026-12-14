import VerifiedTalmud.Catalog
/-! 1:1:4. The first flag marks a separation for holiness, the second one for purity. His is for purity, so they may not. His separation is for holiness, so his brothers may touch him. Rabbi Yoḥanan derives the cow’s rule from a verse, Bar Kappara does not. -/
namespace Talmud.SeparatedForPurityOrHoliness
open Catalog

def words : List String := ["מַה", "בֵין", "כֹּהֵן", "הַשּׂוֹרֵף", "אֶת", "הַפָּרָה", "לַכֹּהֵן", "גָּדוֹל", "בְּיוֹם", "הַכִּיפּוּרִים.", "שֶׁזֶּה", "אַפְרָשָׁתוֹ", "בְטַהֲרָה", "וְאֵין", "אֶחָיו", "הַכֹּהֲנִים", "נוֹגְעִין", "בּוֹ.", "וְזֶה", "אַפְרָשָׁתוֹ", "בִקְדוּשָּׁה", "וְאֶחָיו", "הַכֹּהֲנִים", "נוֹגְעִין", "בּוֹ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "דּוּ", "יְלִיף", "לָהּ", "מִן", "הָדֵין", "קִרְיָיא", "[שֶׁמַּעֲלָה", "הִיא", "בְפָרָה.", "סִילְסוּל", "הִיא", "בְפָרָה.", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּבַר", "קַפָּרָא", "דְלָא", "יְלִיף", "לָהּ", "מִן", "קִרְיָיא]", "לָמָּה", "כָאן", "נוֹגְעִין", "וְכָאן", "אֵין", "נוֹגְעִין.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "אָדָא.", "שֶׁלֹּא", "יְטַמְּאוּ", "אוֹתוֹ", "אֶחָיו", "הַכֹּהֲנִים.", "[וְלֹא", "כָךְ", "אֵינוֹ", "טָמֵא", "מַחְמַת", "הַזִּיָיתוֹ.]", "אָמַר", "רִבִּי", "בּוּן.", "אַף", "בַּר", "קַפָּרָא", "אִית", "לֵיהּ", "מִשּׁוּם", "מַעֲלָה", "הִיא", "בְפָרָה.", "סִילְסוּל", "הִיא", "בְפָרָה."]

abbrev brothersTouch (forHoliness forPurity : Bool) : Bool := forHoliness && !forPurity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 2 = ["דְּרִבִּי", "יוֹחָנָן"]) else
  if p = «bar-kappara» then decide ((words.drop 44).take 2 = ["דְּבַר", "קַפָּרָא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 10).take 7 = ["שֶׁזֶּה", "אַפְרָשָׁתוֹ", "בְטַהֲרָה", "וְאֵין", "אֶחָיו", "הַכֹּהֲנִים", "נוֹגְעִין"]) ∧
    (brothersTouch false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 18).take 6 = ["וְזֶה", "אַפְרָשָׁתוֹ", "בִקְדוּשָּׁה", "וְאֶחָיו", "הַכֹּהֲנִים", "נוֹגְעִין"]) ∧
    (brothersTouch true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeparatedForPurityOrHoliness
