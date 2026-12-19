import VerifiedTalmud.Catalog
/-! 8:3:23. In the account from Rabbi Yirmeyah’s time, the narrator proposes settling venom. The model encodes the passage’s prohibition independently of the prior count. The text expressly retains the prohibition after ten drinkers. -/
namespace Talmud.ExposedWineLaterDrinkers
open Catalog

def words : List String := ["שְׁלֹשָׁה", "אִירְסִין", "הֵן.", "אֵרֶס", "שׁוֹקֵעַ.", "וְאֵירֶס", "צָף.", "וְאֵירֶס", "עוֹמֵד", "כִּסְבָכָה", "מִלְּמַעֲלָה.", "בְּיוֹמוֹי", "דְּרִבִּי", "יִרְמְיָה", "אִיתְגַּלְּיָין", "גּוּגִיָיתֵיהּ", "דְסִדְרָה", "רוּבָּה.", "שָׁתוֹן", "קַדְמִיָין", "וְלֹא", "מֵיתוֹן.", "אֲחַרָיָין", "וּמֵיתוֹן.", "אֲנִי", "אוֹמֵר", "אֵירֶס", "שׁוֹקֵעַ", "הָיָה.", "פָּעֲלַיָיא", "הֲווֹן", "בְּחַקְלָא", "אִיתְגַּלְּיָית", "קוֹלָתָא", "דְמַיָא", "וְאִישְתּוֹן", "מִינָהּ", "קַדְמִיָין", "וְלָא", "מֵיתוֹן.", "אַחֲרָיָין", "וּמֵיתוֹן.", "אֲנִי", "אוֹמֵר", "אֵירֶס", "שׁוֹקֵעַ", "הָיָה.", "וְתַנֵּי", "כֵן", "חָבִית", "שֶׁנִּתְגַּלְּתָה", "וְכֵן", "אֲבַטִּיחַ", "שֶׁנִּיקֻּר", "וְאָכְלוּ", "וְשָׁתוּ", "רִאשׁוֹנִים", "לֹא", "יֹאכְלוּ", "וְיִשְׁתּוּ", "אַחֲרוֹנִים.", "אֲנִי", "אוֹמֵר", "אֵירֶס", "שׁוֹקֵעַ", "הוּא.", "יַיִן", "שֶׁנִּתְגַּלָּה", "וְשָׁתוּ", "מִמֶּנּוּ", "עֲשָׂרָה", "בְנֵי", "אָדָם", "אָסוּר", "לוֹכַל", "וְלִשְׁתּוֹת", "אַחֲרֵיהֶן", "אֲנִי", "אוֹמֵר", "אֵירֶס", "שׁוֹקֵעַ", "הוּא."]

def mayDrinkAfterExposure (_earlierDrinkers : Nat) : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 11).take 3 = ["בְּיוֹמוֹי", "דְּרִבִּי", "יִרְמְיָה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 18).take 11 = ["שָׁתוֹן", "קַדְמִיָין", "וְלֹא", "מֵיתוֹן.", "אֲחַרָיָין", "וּמֵיתוֹן.", "אֲנִי", "אוֹמֵר", "אֵירֶס", "שׁוֹקֵעַ", "הָיָה."]) ∧
    (mayDrinkAfterExposure n = false) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 66).take 11 = ["יַיִן", "שֶׁנִּתְגַּלָּה", "וְשָׁתוּ", "מִמֶּנּוּ", "עֲשָׂרָה", "בְנֵי", "אָדָם", "אָסוּר", "לוֹכַל", "וְלִשְׁתּוֹת", "אַחֲרֵיהֶן"]) ∧
    (mayDrinkAfterExposure 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExposedWineLaterDrinkers
