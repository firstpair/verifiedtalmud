import VerifiedTalmud.Catalog
/-! 5:2:1–2. Each lamp had four ladders and four young priests carrying oil. The first flag marks the days of the celebration; the second selects Rebbi Joshua ben Ḥananiah’s report, which lists the sacrifices, meals and study that filled day and night. -/
namespace Talmud.NoSleepDuringTheWaterDrawing
open Catalog

def paragraph1 : List String := ["משנה:", "מוֹצָאֵי", "יוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁל", "חַג", "הָיוּ", "יוֹרְדִין", "לְעֶזְרַת", "הַנָּשִׁים", "וּמְתַקְּנִין", "שָָׁם", "תִּקּוּן", "גָּדוֹל", "וּמְנוֹרוֹת", "שֶׁל", "זָהָב", "הָיוּ", "שָׁם", "וּסְפָלִים", "שֶׁל", "זָהָב", "בְּרָאשֵׁיהֶן.", "וְאַרְבָּעָה", "סוּלָּמוֹת", "עַל", "כָּל", "מְנוֹרָה", "וּמְנוֹרָה", "וְאַרְבָּעָה", "יְלָדִים", "מִפִּרְחֵי", "כְהוּנָּה", "וּבִידֵיהֶן", "כַּדֵּי", "שֶׁמֶן", "שֶׁל", "מֵאָה", "וְעֶשְׂרִים", "לוֹג", "וְהֵן", "מַטִּילִין", "עַל", "כָּל", "סֵפֶל", "וָסֵפֶל:"]
def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יְהוּשֻׁע", "בֶּן", "חֲנַנְיָה.", "כָּל", "יָמִים", "שֶׁלְשִׂמְחַת", "בֵּית", "הַשּׁוֹאֵבָה", "לֹא", "הָיוּ", "טוֹעֲמִין", "טַעַם", "שֵׁינָה", "כָּל", "עִיקָּר.", "כַּתְּחִילָּה", "הָיוּ", "הוֹלְכִין", "לְהַקְרִיב", "תָּמִיד", "שֶׁלְשַׁחַר.", "מִשָּׁם", "הָיוּ", "הוֹלְכִין", "לְהַקְרִיב", "אֶת", "הַמּוּסָפִין.", "וּמִשָּׁם", "הָיוּ", "הוֹלְכִין", "[לְהַקְרִיב", "נְדָרִים", "וּנְדָבוֹת.", "וּמִשָּׁם", "הָיוּ", "הוֹלְכִין]", "לוֹכַל", "וְלִשְׁתוֹת.", "וּמִשָּׁם", "הָיוּ", "הוֹלְכִין", "לְתַלְמוּד", "תּוֹרָה.", "וּמִשָּׁם", "הָיוּ", "הוֹלְכִין", "לְהַקְרִיב", "תָּמִיד", "שֶׁלְבֵּין", "הָעַרְבַּיִם.", "וּמִשָּׁם", "הָיוּ", "הוֹלְכִין", "לְשִׂמְחַת", "בֵּית", "הַשּׁוֹאֵבָה.", "וְהָא", "תַנֵּי.", "שְׁבוּעָה", "שֶׁלֹּא", "אִישָׁן", "שְׁלֹשָׁה", "יָמִים.", "מַלְקִין", "אוֹתוֹ", "וְיָשֵׁן", "מִיַּד.", "מִתְנַמְנְמִין", "הָיוּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev youths (lamps : Nat) : Nat := 4 * lamps
abbrev sleptAtNight (celebrationDays rebbiYehoshua : Bool) : Bool := !(celebrationDays && rebbiYehoshua)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 50).take 1 = ["יְהוּשֻׁע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 24).take 6 = ["וְאַרְבָּעָה", "סוּלָּמוֹת", "עַל", "כָּל", "מְנוֹרָה", "וּמְנוֹרָה"]) ∧
    (youths 1 = 4 ∧ youths 2 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 58).take 5 = ["לֹא", "הָיוּ", "טוֹעֲמִין", "טַעַם", "שֵׁינָה"]) ∧
    (sleptAtNight true y = false ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.NoSleepDuringTheWaterDrawing
