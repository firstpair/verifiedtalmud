import VerifiedTalmud.Catalog
/-! 4:4:3. Rabbi Yose reports Rabbi Elazar’s ruling on the second sela. Rabbi Yoḥanan’s exclusion applies if either the tithe or its redemption funds do not belong to the redeemer. The test concerns this necessary condition only. Changing who owns the redemption money can change the ownership test only when the tithe already belongs to the redeemer. -/
namespace Talmud.NoFifthOnSecondSela
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "לָעְזָר", "אֵין", "מוֹסִיפִין", "חוֹמֶשׁ", "עַל", "הַסֶּלַע", "הַשְּׁנִיָיה.", "וְהָיָה", "רִבִּי", "לָעְזָר", "מִסְתַּכֵּל", "בֵּיהּ.", "אָמַר", "לֵיהּ", "מָה", "אַתְּ", "מִסְתַּכֵּל", "בִּי.", "אַף", "רִבִּי", "הִילָא", "מוֹדֵי", "בָּהּ", "כַּיי", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "כָּל", "מַעֲשֵׂר", "שֵׁינִי", "שֶׁאֵינוֹ", "הוּא", "וּפִדְיוֹנוֹ", "מִשֶּׁלּוֹ", "אֵינוֹ", "מוֹסִיף", "חוֹמֶשׁ."]

def ownership (produce funds : Bool) := produce && funds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (p f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 5).take 6 = ["אֵין", "מוֹסִיפִין", "חוֹמֶשׁ", "עַל", "הַסֶּלַע", "הַשְּׁנִיָיה."] ∧
     (words.drop 31).take 10 = ["כָּל", "מַעֲשֵׂר", "שֵׁינִי", "שֶׁאֵינוֹ", "הוּא", "וּפִדְיוֹנוֹ", "מִשֶּׁלּוֹ", "אֵינוֹ", "מוֹסִיף", "חוֹמֶשׁ."]) ∧
    (ownership p f = false ↔ p = false ∨ f = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 34).take 7 = ["שֶׁאֵינוֹ", "הוּא", "וּפִדְיוֹנוֹ", "מִשֶּׁלּוֹ", "אֵינוֹ", "מוֹסִיף", "חוֹמֶשׁ."]) ∧
    (ownership p true ≠ ownership p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NoFifthOnSecondSela
