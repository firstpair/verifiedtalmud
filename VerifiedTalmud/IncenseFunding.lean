import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IncenseFunding
open Catalog
set_option autoImplicit false

/-! DISPUTE profane compounding with proper treasury funding held fixed.
The later alignment in Hebrew is used where the English differs. -/
def clears (p : Person) (sacred : Prop) :=
  p = «rabbi-yehoshua-b-levi» ∨ p = «rabbi-yose-b-chanina» ∧ sacred
def parallel (p q : Person) :=
  (p = «rabbi-yose-b-chanina» ∧ q = «shmuel-(amora)») ∨
  (p = «rabbi-yehoshua-b-levi» ∧ q = «rabbi-yochanan-b-napacha»)

def attribution3 : List String := ["דְּאִיתְפַּלְּגוֹן.", "פִיטְּמָהּ", "בַחוּלִין.", "רִבִּי", "יוֹסֶה", "בֶּן", "חֲנִינָה", "אָמַר.", "פְּסוּלָה.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "כְּשֵׁירָה.", "מַה", "טַעֲמָא", "דְרִבִּי", "יוֹסֶי", "בַּר", "חֲנִינָה.", "קוֹדֶשׁ", "הִיא.", "שֶׁתְּהֵא", "הֲבָאֲתָהּ", "בַּקוֹדֶשׁ.", "מַה", "טַעֲמָא", "דְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "קוֹדֶשׁ", "הִיא.", "שֶׁתְּהֵא", "בָאָה", "מִתְּרוּמַת", "הַלִּישְׁכָּה.", "אָמַר", "רִבִּי", "יוֹסֶה", "בֵּירִבִּי", "בּוּן.", "אַתְיָא", "דְרִבִּי", "יוֹסֶי", "בֶּן", "חֲנִינָה", "כִשְׁמוּאֵל", "וּדְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "כְרִבִּי", "יוֹחָנָן.", "דְּתַנִּינָן.", "הַמַּקְדִּישׁ", "נְכָסָיו", "וְהָיוּ", "בָּהֶן", "דְּבָרִים", "רְאוּיִין", "לְקָרְבְּנוֹת", "צִיבּוּר.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "קְטוֹרֶת.", "אָמַר", "רִבִּי", "הוֹשַׁעְיָה.", "תִּיפְתָּר", "בְּאוֹמָּן", "מִשֶּׁל", "בֵּית", "אֶבְטִינָס", "[שֶׁהָיָה", "נוֹטֵל", "בִּשְׂכָרוֹ", "קְטוֹרֶת.]", "וּדְרִבִּי", "יוֹסֶי", "בֶּן", "חֲנִינָה", "כִשְׁמוּאֵל.", "דְּאָמַר", "רִבִּי", "חוּנָה", "בְשֵׁם", "שְׂמוּאֵל.", "מַכְתֶּשֶׁת", "עָשׂוּ", "אוֹתָהּ", "כְּלִי", "שָׁרֵת", "לַקּוֹדֶשׁ.", "אָמַר", "רִבִּי", "יוֹסֶה", "בֵּירִבִּי", "בּוּן.", "אָמְרָהּ", "רִבִּי", "חוּנָה", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "דָּבָר", "שֶׁקָּדַשׁ", "בְּכֶלִי", "נִפְדֶּה.", "אָמַר", "לֵיהּ.", "וְלָאו", "שְׁמוּאֵל", "הוּא.", "וּשְׁמוּאֵל", "אָמַר.", "קַל", "הוּא", "בְמוֹתָר.", "דְּאִיתְפַּלְּגוֹן.", "הוֹתִירוּ", "תְמִידִין.", "שְׁמוּאֵל", "אָמַר.", "נִפְדִּין", "כִתְמִימִין.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "נִפְדִּין", "כִפְסוּלֵי", "הַמּוּקְדָּשִׁין.", "הוֹתִירוּ", "שְׂעִירִים.", "עַל", "דַּעְתֵּיהּ", "דִּשְׁמוּאֵל.", "אִם", "עוֹלָה", "נִפְדִּית", "לֹא", "כָּל", "שֶׁכֵּן", "חַטָּאת.", "עַל", "דַּעְתֵּיהּ", "דִּרִבִּי", "יוֹחָנָן", "רִבִּי", "זְעוּרָא", "אָמַר.", "יִרִעוּ.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "מְקַיְיצִים", "בָּהּ", "אֶת", "הַמִּזְבֵּחַ.", "וְקַשְׁיָא.", "יֵשׁ", "חַטָּאת", "קְרֵיבָה", "עוֹלָה.", "אָמַר", "רִבִּי", "יוֹסֵה.", "שַׁנְיָא", "הִיא.", "שֶׁאֶין", "קָרְבְּנוֹת", "צִיבּוּר", "נִקָבָּעִין", "אֶלָּא", "בִשְׁחִיטָה.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "בֶּן", "תְּרַדְיוֹן.", "תְּנַיי", "בֵית", "דִּין", "הוּא", "עַל", "הַמּוֹתָרוֹת", "שֶׁיִּקְרְבוּ", "עוֹלוֹת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution3.drop 44).take 5 = ["דְרִבִּי", "יוֹסֶי", "בֶּן", "חֲנִינָה", "כִשְׁמוּאֵל"]) else
  if p = «shmuel-(amora)» then decide ((attribution3.drop 48).take 2 = ["כִשְׁמוּאֵל", "וּדְרִבִּי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution3.drop 49).take 6 = ["וּדְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "כְרִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 53).take 2 = ["כְרִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution3.drop 39).take 5 = ["רִבִּי", "יוֹסֶה", "בֵּירִבִּי", "בּוּן.", "אַתְיָא"]) else
  if p = «rabbi-oshaya» then decide ((attribution3.drop 69).take 2 = ["רִבִּי", "הוֹשַׁעְיָה."]) else
  if p = «eutinos» then decide ((attribution3.drop 74).take 2 = ["בֵּית", "אֶבְטִינָס"]) else
  if p = «rebbi-huna» then decide ((attribution3.drop 86).take 3 = ["רִבִּי", "חוּנָה", "בְשֵׁם"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 104).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵה."]) else
  if p = «rav-zera» then decide ((attribution3.drop 150).take 2 = ["רִבִּי", "זְעוּרָא"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution3.drop 155).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  if p = «rabbi-hananyah-b-teradyon» then decide ((attribution3.drop 181).take 4 = ["רִבִּי", "חֲנַנְיָה", "בֶּן", "תְּרַדְיוֹן."]) else
  false

theorem difference (s : Prop) :
    (participant «rabbi-yose-b-chanina» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «eutinos» = true ∧
     participant «rebbi-huna» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-hananyah-b-teradyon» = true) ∧
    ((clears «rabbi-yehoshua-b-levi» s ∧ ¬clears «rabbi-yose-b-chanina» s) ↔ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [clears,show «rabbi-yose-b-chanina» ≠ «rabbi-yehoshua-b-levi» by decide]

theorem identify (p q : Person) (h : parallel p q) :
    (participant «rabbi-yose-b-chanina» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «eutinos» = true ∧
     participant «rebbi-huna» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-hananyah-b-teradyon» = true) ∧
    (clears p False ↔ q = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [clears] <;> decide

theorem competing_alignment (p : Person) (h : parallel p «shmuel-(amora)») :
    (participant «rabbi-yose-b-chanina» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «eutinos» = true ∧
     participant «rebbi-huna» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-hananyah-b-teradyon» = true) ∧
    (p ≠ «rabbi-yehoshua-b-levi») := by
  refine ⟨by decide, ?_⟩
  have : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  have : «rabbi-yose-b-chanina» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold parallel at h
  grind

end Talmud.IncenseFunding
