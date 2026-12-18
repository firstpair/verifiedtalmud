import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SignsWitnesses
open Catalog
set_option autoImplicit false

def proofCount (p : Person) (a b : Nat) := p=«rabbi-haggai» ∧ (2≤a ∧ 2≤b)

def attribution23 : List String := ["כְּהָדָא.", "אֵין", "מְקַבְּלִין", "הָעֵדִים", "אֶלָּא", "אִם", "רָאוּ", "שְׁנֵיהֶן", "כְּאַחַת.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "קָרְחָה", "אוֹמֵר.", "אֲפִילוּ", "זֶה", "אַחַר", "זֶה.", "רִבִּי", "יִרְמְיָה", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "בְּשֵׁם", "רַב", "יִצְחָק", "שֶׁאָמַר", "בְּשֵׁם", "רַב.", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "יְהוֹשֻׁעַ", "בְּעֵידֵי", "בְכוֹרָה", "וְעֵידֵי", "חֲזָקָה.", "רִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "יִרְמְיָה.", "אַף", "בְּעֵידֵי", "סֵימָנִין", "כֵּן.", "מֵהָדָא", "פְשִׁיטָא", "בְּשֶׁזֶּה", "אוֹמֵר.", "רָאִיתִי", "שְׁתֵּי", "שְׂעָרוּת", "בְּגַבּוֹ.", "וְאֶחָד", "אוֹמֵר.", "רָאִיתִי", "שְׂעָרָה", "אַחַת", "בְּגַבּוֹ.", "וְאֶחָד", "אוֹמֵר.", "רָאִיתִי", "אַחַת", "בִּכְרֵיסוֹ.", "לֹא", "כְלוּם", "הִיא.", "כָּל", "שֶׁכֵּן", "גַּבּוֹ", "וְגַבּוֹ.", "שְׁנַיִם", "אוֹמְרִים.", "רָאִינוּ", "שְׂעָרָה", "אַחַת", "בְּגַבּוֹ.", "וְאֶחָד", "אוֹמֵר.", "רָאִיתִי", "שְׂעָרָה", "אַחַת", "בְּכְרֵיסוֹ.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "רִבִּי", "הוֹשַׁעְיָה", "בַּר", "רִבִּי", "שַׁמַּי.", "חַד", "אָמַר.", "פָּסוּל.", "וְחַד", "אָמַר.", "כָּשֵׁר.", "מָאן", "דְּאָמַר", "פָּסוּל.", "בְּמֵעִיד", "בַּחֲצִי", "סֵימָן.", "וּמָאן", "דְּאָמַר", "כָּשֵׁר.", "אֲנִי", "אוֹמֵר.", "שֶׁמָּא", "נִשְׁרָה.", "אֶחָד", "אוֹמֵר.", "רָאִיתִי", "שְׁתֵּי", "שְׂעָרוּת", "בְּגַבּוֹ.", "וְאֶחָד", "אוֹמֵר.", "רָאִיתִי", "שְׁנַיִם", "בִּכְרֵיסוֹ.", "רִבִּי", "בָּא", "אָמַר.", "דִּבְרֵי", "הַכֹּל", "כָּשֵׁר.", "רִבִּי", "חַגַּיי", "אָמַר.", "דִּבְרֵי", "הַכֹּל", "פָּסוּל.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "בְּמַחֲלוֹקֶת.", "רִבִּי", "יוּדָן", "אָמַר.", "בְּמַחֲלוֹקֶת.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵי", "לְרִבִּי", "חַגַּיי.", "הָא", "רִבִּי", "יוּדָן", "סָבַר", "כְּוָותִי.", "אָמַר", "לֵיהּ.", "עַל", "דְּרַבֵּיהּ", "אֲנָא", "פְלִיג", "כָּל", "שֶׁכֵּן", "עֲלוֹי.", "אָמַר", "רִבִּי", "מָנָא.", "יְאוּת", "אָמַר", "רִבִּי", "חַגַּיי.", "אִילּוּ", "שְׁטָר", "שֶׁמְחוּתָם", "בְּאַרְבָּעָה", "חוֹתָמוֹת", "זֶה", "מַתִּיר", "עַל", "ב׳", "וְזֶה", "מְעוֹרֵר", "עַל", "ב׳", "וְקָרָא", "עָלָיו", "עֶרֶר.", "שֶׁמָּא", "כְלוּם", "הוּא.", "וְאֵין", "כָּל", "חֲתִימָה", "צְרִיכָה", "שְׁנֵי", "עֵדִים.", "וָכָא", "כָּל", "סֵימָן", "וְסֵימָן", "צָרִיךְ", "שְׁנֵי", "עֵדִים.", "רִבִּי", "חֲנִינָה", "שָׁמַע", "לָהּ", "מִשְּׁנֵי", "חֲזָקָה.", "אִילּוּ", "אֶחָד", "מֵעִידוֹ", "שֶׁאֲכָלָהּ", "שָׁנָה", "אַחַת", "וּב׳", "וְג׳.", "וְאֶחָד", "מֵעִידוֹ", "שֶׁאֲכָלָהּ", "ד׳", "וְה׳.", "שֶׁמָּא", "כְלוּם", "הוּא.", "וְאֵין", "כָּל", "חֲזָקָה", "צְרִיכָה", "שְׁנֵי", "עֵדִים.", "הָכָא", "כָּל", "סֵימָן", "וְסֵימָן", "צָרִיךְ", "שְׁנֵי", "עֵדִים."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((attribution23.drop 9).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "קָרְחָה"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution23.drop 18).take 4 = ["רִבִּי", "יִרְמְיָה", "רִבִּי", "שְׁמוּאֵל"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution23.drop 20).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  if p = «rabbi-yitzhak» then decide ((attribution23.drop 25).take 3 = ["בְּשֵׁם", "רַב", "יִצְחָק"]) else
  if p = «rav» then decide ((attribution23.drop 29).take 2 = ["בְּשֵׁם", "רַב."]) else
  if p = «rabbi-abba» then decide ((attribution23.drop 39).take 3 = ["רִבִּי", "בָּא", "בְשֵׁם"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution23.drop 86).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rebbi-hoshaia-b-rebbi-shammai» then decide ((attribution23.drop 90).take 5 = ["רִבִּי", "הוֹשַׁעְיָה", "בַּר", "רִבִּי", "שַׁמַּי."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution23.drop 137).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר."]) else
  if p = «rabbi-yudan» then decide ((attribution23.drop 141).take 3 = ["רִבִּי", "יוּדָן", "אָמַר."]) else
  if p = «mana-witness-signs» then decide ((attribution23.drop 166).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution23.drop 204).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  false

theorem minimum (a b : Nat) (h : proofCount «rabbi-haggai» a b) : (participant «rabbi-yehoshua-b-korha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rav» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rebbi-hoshaia-b-rebbi-shammai» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «mana-witness-signs» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (4≤a+b ∧ (a+b=4 → a=b)) := by
  refine ⟨by decide, ?_⟩
  unfold proofCount at *
  grind

theorem aggregate (a b : Nat) (h : a+b=4) : (participant «rabbi-yehoshua-b-korha» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rav» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rebbi-hoshaia-b-rebbi-shammai» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «mana-witness-signs» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (proofCount «rabbi-haggai» a b ↔ a=b) := by
  refine ⟨by decide, ?_⟩
  unfold proofCount at *
  grind

end Talmud.SignsWitnesses
