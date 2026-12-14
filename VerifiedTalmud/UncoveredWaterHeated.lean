import VerifiedTalmud.Catalog
/-! 8:3:17–18. A true flag marks cold water that was heated, a false flag hot water that cooled. The inference drawn from each statement permits one kind. Both kinds are forbidden. This differs from each of the other two views in exactly one case. Rabbi Neḥemya’s leniency in the preceding paragraph concerns baking. -/
namespace Talmud.UncoveredWaterHeated
open Catalog

def paragraph17 : List String := ["תַּנֵּי", "מַיִם", "שֶׁנִּתְגַּלּוּ", "לֹא", "יִרְבַּץ", "בָּהֶן", "בְּתוֹךְ", "בֵּיתוֹ", "וְלֹא", "יִשְׁפְּכֵם", "בִּרְשׁוּת", "הָרַבִּים", "וְלֹא", "יַשְׁקֶה", "לְגוֹי", "וְלֹא", "יַשְׁקֶה", "מֵהֶן", "בְּהֵמַת", "חֲבֵירוֹ", "אֲבָל", "מַשְׁקֶה", "הוּא", "בְהֶמְתּוֹ.", "מַיִם", "שֶׁנִּתְגַּלּוּ", "לֹא", "יַשְׁרֶה", "בָהֶן", "אֶת", "הַטִּיט", "וְלֹא", "יְכַבֵּס", "בָּהֶן", "אֶת", "הַכֵּלִים", "וְלֹא", "יַדִּיחַ", "בָּהֶן", "קְעָרוֹת", "כּוֹסוֹת", "וְתַמְחוּיִין.", "וְאֵין", "צָרִיךְ", "לוֹמַר", "פָּנָיו", "יָדָיו", "וְרַגְלָיו.", "אֲחֵרִים", "אוֹמְרִים", "לֹא", "אָסְרוּ", "אֶלָּא", "מְקוֹם", "סִירְטָא.", "פָּנָיו", "כְּסִירְטָא", "הֵם.", "רֹאשׁ", "אֶצְבָּעוֹת", "יָדָיו", "וְרַגְלָיו", "כְּסִירְטָא", "הֵן.", "מַיִם", "שֶׁנִּתְגַּלּוּ", "לֹא", "יְגַבֵּל", "בָּהֶן", "אֶת", "הָעִיסָּה.", "רִבִּי", "נְחֶמְיָה", "אָמַר", "אֲפִיָיה", "מוּתָּר", "מִפְּנֵי", "שֶׁאֵירֶס", "נָחָשׁ", "כַּלֵּה", "בְּאוּר.", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר", "בִּשְׁאֵינָהּ", "נוֹפֶלֶת.", "אֲבָל", "אִם", "הָיְתָה", "נוֹפֶלֶת", "אָסוּר."]
def paragraph18 : List String := ["הַכֹּל", "מוֹדִין", "בְּמַיִם", "שֶׁהוּחְמוּ", "שֶׁאָסוּר.", "מַה", "בֵּין", "פַּת", "מַה", "בֵּין", "הַמַּיִם.", "כָּאן", "הָאוֹר", "שׁוֹלֵט", "וְכָאן", "אֵין", "הָאוֹר", "שׁוֹלֵט.", "כָּאן", "הַכֵּלִי", "מַפְסִיק", "וְכָאן", "אֵין", "הַכֵּלִי", "מַפְסִיק.", "שְׁמוּאֵל", "אָמַר", "מַה", "יַעֲשֶׂה", "לִי", "רָשָׁע", "זֶה", "אֵין", "אֲנִי", "שׁוֹתֶה", "אֶלָּא", "חַמִּין.", "מִילְתֵיהּ", "אָמַר", "צוֹנִין", "שֶׁנַּעֲשׂוּ", "חַמִּין", "מוּתָּרִין.", "אָמַר", "רִבִּי", "חֲנִינָה", "רָשָׁע", "זֶה", "דַּעְתּוֹ", "נְקִיָיה", "וְאֵינוֹ", "שׁוֹתֶה", "חַמִּין", "שֶׁנַּעֲשׂוּ", "צוֹנִין.", "מִילְתֵיהּ", "אָמַר", "חַמִּין", "וְנַּעֲשׂוּ", "צוֹנִין", "מוּתָּרִין.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "בֵּין", "זֶה", "בֵין", "זֶה", "אָסוּר.", "מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן", "חַמִּין", "כָּל", "זְמָן", "שֶׁמַּעֲלִין", "הֲבָל", "הֲרֵי", "אֶלּוּ", "מוּתָּרִין.", "אֲבָל", "מַיִם", "הַמְּגוּלִּין", "אַף", "עַל", "פִּי", "שֶׁמְּחַמְּמָן", "הֲרֵי", "אֵלּוּ", "אֲסוּרִין.", "מֵי", "כְּבָשִּׁין", "וּמֵי", "שְׁלָקוֹת", "וּמֵי", "תוּרְמוֹסִין", "הֲרֵי", "אֶלּוּ", "מוּתָּרִין.", "מַיִם", "שֶׁהִדִּיחַ", "בָּהֶן", "כְּבָשִּׁין", "וּשְׁלָקִין", "וְתֶרְמוֹסִין", "הֲרֵי", "אֵלּוּ", "אֲסוּרִין.", "הִדִּיחַ", "בָּהֶן", "עֲנָבִים", "וְאוֹבְשִׁין", "לְחוֹלֶה", "אָסוּר."]

def words : List String := paragraph17 ++ paragraph18
abbrev shmuelAllows (coldThenHeated : Bool) := coldThenHeated
abbrev haninaAllows (coldThenHeated : Bool) := !coldThenHeated
abbrev yohananAllows (_coldThenHeated : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 72).take 1 = ["נְחֶמְיָה"]) else
  if p = «rabbi-simon» then decide ((words.drop 82).take 1 = ["סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 85).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 121).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 141).take 1 = ["חֲנִינָה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 158).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 161).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 135).take 4 = ["צוֹנִין", "שֶׁנַּעֲשׂוּ", "חַמִּין", "מוּתָּרִין."] ∧
     (words.drop 153).take 4 = ["חַמִּין", "וְנַּעֲשׂוּ", "צוֹנִין", "מוּתָּרִין."]) ∧
    (shmuelAllows c ≠ haninaAllows c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 162).take 5 = ["בֵּין", "זֶה", "בֵין", "זֶה", "אָסוּר."] ∧
     (words.drop 71).take 10 = ["רִבִּי", "נְחֶמְיָה", "אָמַר", "אֲפִיָיה", "מוּתָּר", "מִפְּנֵי", "שֶׁאֵירֶס", "נָחָשׁ", "כַּלֵּה", "בְּאוּר."]) ∧
    (yohananAllows c = false ∧ (shmuelAllows c ≠ yohananAllows c ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UncoveredWaterHeated
