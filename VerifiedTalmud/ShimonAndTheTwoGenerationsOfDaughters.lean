import VerifiedTalmud.Catalog
/-! 4:1:4. Track the initial proposal and the subsequent distinction between daughters and granddaughters. The generation condition changes the answer only in the sincere first-generation case. The later objection to this proposal remains open. Treat an additional qualification suggested by the discussion of age as an independent test. Under the proposed two-stage screen it can exclude a case only after both the motive and generation tests have passed. No age ruling is inferred by this comparison. -/
namespace Talmud.ShimonAndTheTwoGenerationsOfDaughters
open Catalog

def words : List String := ["אִילֵּין", "בְּנוֹת", "בַּרְזִיליי", "לְשֵׁם", "שָׁמַיִם", "נִתְגַיירוּ", "אוֹ", "שֶׁלֹּא", "לְשֵׁם", "שָׁמַיִם", "נִתְגַּיְירוּ.", "אִין", "תֵּימַר.", "לְשֵׁם", "שָׁמַיִם", "נִתְגַיירוּ.", "יֹאכְלוּ", "בְקָדְשֵׁי", "הַקָּדָשִׁים.", "וְאִין", "תֵּימַר.", "שֶׁלֹּא", "לְשֵׁם", "שָׁמַיִם", "נִתְגַיירוּ.", "אֲפִילוּ", "בְקָדְשֵׁי", "הַגְּבוּל", "לֹא", "יֹאכְלוּ.", "אֲפִילוּ", "תֵימַר.", "לְשׁוּם", "שָׁמַיִם", "נִתְגַיירוּ.", "וְגִיּוֹרֶת", "לֹא", "כְזוֹנָה", "הִיא", "אֶצֶל", "כְּהוּנָּה.", "פָּתַר", "לָהּ.", "לֹא", "הָיוּ", "בָנוֹת", "אֶלָּא", "בְּנוֹת", "בָּנוֹת.", "וְאִין", "מִבְּנוֹת", "בָּנוֹת", "כְּיִשְׂרָאֵל", "הֵם.", "וּכְרִבִּי", "שִׁמְעוֹן.", "דְּרִבִּי", "שִׁמְעוֹן", "אָמַר.", "גִּיּוֹרֶת", "שֶׁנִּתְגַּיְירָה", "פָּחוֹת", "מִבַּת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד.", "לֹא", "הָיָה", "בָהּ", "דַּעַת", "לִטְבּוֹל", "אוֹ", "מִשֶּׁהִטְבִּילָה", "אוֹתָהּ", "מִכֵּיוָן", "שֶׁהִיא", "חוֹזֶרֶת", "וְטוֹבֶלֶת", "לְשֵׁם", "קְדוּשַּׁת", "יִשְׂרָאֵל", "כָּל", "אַחַת", "גִּיּוֹרֶת", "הִיא", "וְגִיּוֹרֶת", "כְּזוֹנָה", "הִיא", "אֶצֶל", "הַכְּהוּנָּה."]

def initial (sincere : Bool) := sincere
def revised (sincere granddaughter : Bool) := sincere && granddaughter

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 56).take 3 = ["דְּרִבִּי", "שִׁמְעוֹן", "אָמַר."]) else
  false

theorem textualCase (s g : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 6 = ["לְשֵׁם", "שָׁמַיִם", "נִתְגַיירוּ.", "יֹאכְלוּ", "בְקָדְשֵׁי", "הַקָּדָשִׁים."] ∧
     (words.drop 30).take 5 = ["אֲפִילוּ", "תֵימַר.", "לְשׁוּם", "שָׁמַיִם", "נִתְגַיירוּ."] ∧
     (words.drop 43).take 6 = ["לֹא", "הָיוּ", "בָנוֹת", "אֶלָּא", "בְּנוֹת", "בָּנוֹת."]) ∧
    (initial s ≠ revised s g ↔ s = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence (s g a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 49).take 5 = ["וְאִין", "מִבְּנוֹת", "בָּנוֹת", "כְּיִשְׂרָאֵל", "הֵם."] ∧
     (words.drop 56).take 11 = ["דְּרִבִּי", "שִׁמְעוֹן", "אָמַר.", "גִּיּוֹרֶת", "שֶׁנִּתְגַּיְירָה", "פָּחוֹת", "מִבַּת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד."]) ∧
    (revised s g ≠ (revised s g && a) ↔ s = true ∧ g = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> cases a <;> decide

end Talmud.ShimonAndTheTwoGenerationsOfDaughters
