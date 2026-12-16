import VerifiedTalmud.Catalog
/-! 4:2:2. Rabbi Neḥunya ben HaKanah is named immediately above. Apply the same binary test independently to purity and permission. Excluding both directions of error forces the announced ruling to match the case. Encode exertion and diligence as the first two coordinates. Both groups share them. The final coordinate records the different end attributed to each pursuit in the prayer. -/
namespace Talmud.EnteringAndLeavingTheHouseOfStudy
open Catalog

def words : List String := ["הלכה:", "בִּכְנִיסָתוֹ", "מַהוּ", "אוֹמֵר", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהַי", "וֵאלֹהֵי", "אֲבוֹתַי", "שֶׁלֹּא", "אַקְפִּיד", "כְּנֶגֶד", "חֲבֵרַי", "וְלֹא", "חֲבֵרַי", "יַקְפִּידוּ", "כְנֶגְדִּי.", "שֶׁלֹּא", "נְטַמֵּא", "אֶת", "הַטָּהוֹר", "וְלֹא", "נְטָהֵר", "אֶת", "הַטָּמֵא.", "שֶׁלֹּא", "נֶאֱסוֹר", "אֶת", "הַמּוּתָּר", "וְלֹא", "נַתִּיר", "אֶת", "הָאָסוּר.", "וְנִמְצֵאתִי", "מִתְבַּיֵּיש", "לְעוֹלָם", "הַזֶּה", "וּלְעוֹלָם", "הַבָּא.", "וּבִיצִיאָתוֹ", "מַהוּ", "אוֹמֵר", "מוֹדֶה", "אֲנִי", "לְפָנֶיךָ", "יי", "אֱלֹהַי", "וֵאלֹהֵי", "אֲבוֹתַי", "שֶׁנָּתַתָּ", "חֶלְקִי", "מִיּוֹשְׁבֵי", "בֵית", "הַמִּדְרָשׁ", "וּבָתֵּי", "כְנֵיסִיּוֹת", "וְלֹא", "נָתַתָּ", "חֶלְקִי", "בְּבָתֵּי", "תֶּרַטִּיּוֹת", "וּבְבָתֵּי", "קִרְקֻסִּיּוֹת", "שֶׁאֲנִי", "עָמֵל", "וְהֵן", "עֲמֵלִין.", "אֲנִי", "שׁוֹקֵד", "וְהֵן", "שׁוֹקְדִין.", "אֲנִי", "עָמֵל", "לִירֵשׁ", "גַּן", "עֵדֶן.", "וְהֵן", "עֲמֵלִין", "לִבְאֵר", "שַׁחַת", "שֶׁנֶּאֱמַר", "כִּי", "לֹא", "תַעֲזוֹב", "נַפְשִׁי", "לִשְׁאוֹל", "לֹא", "תִתֵּן", "חֲסִידֶךָ", "לִרְאוֹת", "שָׁחַת."]

abbrev accurate1017 (actual stated : Bool) := (actual = true → stated = true) ∧ (actual = false → stated = false)
abbrev exit1017 (study : Bool) := (true, true, study)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehunya-b-hakanah» then decide ((words.drop 1).take 3 = ["בִּכְנִיסָתוֹ", "מַהוּ", "אוֹמֵר"]) else
  false

theorem textualCase (p q a b : Bool) :
    (inPassage «rabbi-nehunya-b-hakanah» = true ∧
     (words.drop 19).take 8 = ["שֶׁלֹּא", "נְטַמֵּא", "אֶת", "הַטָּהוֹר", "וְלֹא", "נְטָהֵר", "אֶת", "הַטָּמֵא."] ∧
     (words.drop 27).take 8 = ["שֶׁלֹּא", "נֶאֱסוֹר", "אֶת", "הַמּוּתָּר", "וְלֹא", "נַתִּיר", "אֶת", "הָאָסוּר."]) ∧
    (accurate1017 p q ∧ accurate1017 a b ↔ (p,a) = (q,b)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-nehunya-b-hakanah» = true ∧
     (words.drop 65).take 4 = ["שֶׁאֲנִי", "עָמֵל", "וְהֵן", "עֲמֵלִין."] ∧
     (words.drop 69).take 4 = ["אֲנִי", "שׁוֹקֵד", "וְהֵן", "שׁוֹקְדִין."] ∧
     (words.drop 73).take 5 = ["אֲנִי", "עָמֵל", "לִירֵשׁ", "גַּן", "עֵדֶן."]) ∧
    ((exit1017 true).1 = (exit1017 false).1 ∧ (exit1017 true).2.1 = (exit1017 false).2.1 ∧ (exit1017 true).2.2 ≠ (exit1017 false).2.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnteringAndLeavingTheHouseOfStudy
