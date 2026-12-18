import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:2:15. A true flag selects the opinion of Rabbi Shimon ben Lakish and a false flag that of Rabbi Yoḥanan. The passage immediately questions this assignment. Count the five olive-bulks eaten as separate units. -/
namespace Talmud.FiveOlivesBeforeAppointment
open Catalog

def words : List String := ["אָכַל", "חֲמִשָּׁה", "זֵיתִים", "וְנִתְוַודַּע", "לוֹ", "בִסְפֵיקָן", "עַד", "שֶׁלֹּא", "נִתְמַנֶּה", "וּבְבֵית", "דִּין", "מִשֶּׁנִּתְמַנֶּה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "חַיָיב.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "פָּטוּר.", "כֵּן", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "לְחִיּוּב", "לֹא", "לִפְטוֹר.", "אֶלָּא", "כֵינִי.", "אָכַל", "חֲמִשָּׁה", "זֵיתִים", "וְנִתְוַודַּע", "לוֹ", "בִסְפֵיקָן", "מִשֶּׁנִּתְמַנֶּה", "וּבְבֵית", "דִּין", "מִשֶׁעָבַר.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "דּו", "אָמַר.", "נִתְכַּפֵּר", "מִקְצָת", "הַחֵט", "לֹא", "נִתְכַּפֵּר", "כּוּלּוֹ.", "דּוּ", "אָמַר.", "פָּטוּר.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "דּו", "אָמַר.", "נִתְכַּפֵּר", "מִקְצָת", "הַחֵט", "נִתְכַּפֵּר", "כּוּלּוֹ.", "דּוּ", "אָמַר.", "חַיָיב.", "הַכֹּל", "מוֹדִין", "שֶׁאִם", "הָיְתָה", "רִאשׁוֹנָה", "קַיֶימֶת", "שֶׁהִיא", "נִדְחֵית.", "מַה", "יֵעָשֶׂה", "בָהּ.", "רִבִּי", "יָסָא", "אָמַר.", "תְּלוּיָה", "בְכַפָּרָה.", "אָמַר", "רִבִּי", "זְעִירָא.", "כָּל", "שֶׁלֹּא", "נִרְאֵית", "לֹא", "הִיא", "וְלֹא", "דָמֶיהָ", "מֵתָה", "מִיָּד."]

abbrev liable (lakishView : Bool) := lakishView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוֹחָנָן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 87).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rav-zera» then decide ((words.drop 93).take 2 = ["רִבִּי", "זְעִירָא."]) else
  false

theorem textualCase (v : Bool) :
    (participant «rabbi-assi» = true ∧
     participant «rav-zera» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 7 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "חַיָיב."]) ∧
    (liable v = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (n : Nat) :
    (participant «rabbi-assi» = true ∧
     participant «rav-zera» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["אָכַל", "חֲמִשָּׁה", "זֵיתִים"]) ∧
    (n = 5 → n - 1 = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveOlivesBeforeAppointment
