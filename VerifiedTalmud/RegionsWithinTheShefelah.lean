import VerifiedTalmud.Catalog
/-! 9:2:6–7. Regions: 1 mountain, 2 lowland, 3 valley; local 0 marks a depression or hill with no region of its own, which follows its surroundings. Rebbi Yose is taken as Rabbi Yose b. Zevida by the project’s Jerusalem Talmud convention. Stretch 1 is Bet Ḥoron to Emmaus, mountain; stretch 2 Emmaus to Lydda, lowland; stretch 3 Lydda to the sea, valley. -/
namespace Talmud.RegionsWithinTheShefelah
open Catalog

def paragraph6 : List String := ["שְׁפֵלָה", "שֶׁבְּהַר", "כְּהַר", "וְשֶׁבִּשְׁפֵלָה", "כִּשְׁפֵלָה.", "מִן", "מַה", "דְתַנָּא", "הַר", "וְהָרָם", "עֵמֶק", "וְעִמְקוֹ", "שֶׁפֶל", "וּשְׁפֵלָתוֹ", "הָדָא", "אָמְרָה", "שְׁפֵלָה", "שֶׁבְּהַר", "כְּהַר", "וְהַר", "שֶׁבִּשְׁפֵלָה", "כִּשְׁפֵלָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "מַתְנִיתִין", "אָמַר", "כֵּן", "וְהָהָר", "שֶׁלָּהּ", "כְּהַר", "הַמֶּלֶךְ."]
def paragraph7 : List String := ["מִבֵּית", "חוֹרוֹן", "וְעַד", "הַיָּם", "מְדִינָה", "אַחַת", "פָּרָא", "כוֹרִין.", "אָמַר", "רִבִּי", "יוֹחָנָן", "עוֹד", "הִיא", "יֵשׁ", "בָּהּ", "הַר", "וּשְׁפֵלָה", "וְעֵמֶק.", "מִבֵּית", "חוֹרוֹן", "וְעַד", "אֶמָּאוּס", "הַר", "מֵאֶמָּאוּס", "וְעַד", "לוֹד", "שְׁפֵלָה", "מִלּוֹד", "וְעַד", "הַיָּם", "עֵמֶק.", "נִיתְנוּ", "אַרְבַּע", "מְעוּרָבוֹת", "הֵן."]

def words : List String := paragraph6 ++ paragraph7
abbrev classify (surrounding own : Nat) : Nat := if own = 0 then surrounding else own
abbrev segment (stretch : Nat) : Nat := if stretch = 1 then 1 else if stretch = 2 then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 22).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי", "מַתְנִיתִין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 4 = ["אָמַר", "רִבִּי", "יוֹחָנָן", "עוֹד"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 5 = ["הָדָא", "אָמְרָה", "שְׁפֵלָה", "שֶׁבְּהַר", "כְּהַר"]) ∧
    (classify 1 0 = 1 ∧ classify 2 0 = 2 ∧ classify 2 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 50).take 12 = ["מִבֵּית", "חוֹרוֹן", "וְעַד", "אֶמָּאוּס", "הַר", "מֵאֶמָּאוּס", "וְעַד", "לוֹד", "שְׁפֵלָה", "מִלּוֹד", "וְעַד", "הַיָּם"]) ∧
    (segment 1 = 1 ∧ segment 2 = 2 ∧ segment 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RegionsWithinTheShefelah
