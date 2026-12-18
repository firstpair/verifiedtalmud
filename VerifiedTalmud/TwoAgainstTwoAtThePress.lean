import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 2:3:9. From the reported two against two, moving one voice across rather than merely removing it produces a margin of two. This calculation does not prescribe how to rule. Relative to a tied tally, numerical advantage is equivalent to adding more voices on one side than the other. The final report still withholds a decision. -/
namespace Talmud.TwoAgainstTwoAtThePress
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "לַעִאיי", "אוֹמֵר", "מִשּׁוּם", "רִבִּי", "לִיעֶזֶר", "תּוֹרְמִין", "מִן", "הַטָּהוֹר", "עַל", "הַטָּמֵא", "בְּלַח.", "כֵּיצַד", "כָּבַשׁ", "זֵיתִין", "בְּטוּמְאָה", "וְהוּא", "מְבַקֵּשׁ", "לְתוֹרְמָן", "בְּטָהֳרָה", "מֵבִיא", "מַשְׁפֵּךְ", "שֶׁאֵין", "בְּפִיו", "כְּבֵיצָה", "וּמְמַלֵּא", "אוֹתוֹ", "זֵתִים", "וְנוֹתְנוֹ", "עַל", "פִּי", "חָבִית.", "וְנִמְצָא", "תוֹרֵם", "מִן", "הַמּוּקָּף.", "לָמָּה", "לִי", "פָּחוֹת", "מִכְּבֵיצָה.", "אֲפִילוּ", "כְבֵיצָה", "וְלֹא", "פֵּירוּרִין", "אִינּוּן.", "שֶׁלֹּא", "לְטַמְּאוֹת", "זֵיתִים", "הַרְבֶּה.", "אָמְרוּ", "לוֹ", "אֵין", "לָךְ", "קָרוּי", "לַח", "אֶלָּא", "יַיִן", "וְשֶׁמֶן", "בִּלְבַד.", "הֵיךְ", "עֲבִידָא", "קוֹרָה", "אַחַת", "לִשְׁתֵּי", "בּוֹרוֹת.", "שְׁתֵּי", "קוֹרוֹת", "לְבוֹר", "אֶחָד.", "[נִיחָא", "קוֹרָה", "אַחַת", "לִשְׁנֵי", "בּוֹרוֹת.", "אֶלָּא", "שְׁנֵי", "קוֹרוֹת", "לְבוֹר", "אֶחָד]", "מִכֵּיוָן", "שֶׁנִּטְמָא", "מִקְצָתוֹ", "אֵין", "כּולּוֹ", "טָמֵא.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "יָסָא", "תִּיפְתַּר", "שֶׁהָיָה", "בְדַעְתּוֹ", "לַעֲשׂוֹתָן", "תְּפִיסָה", "אַחַת", "וְנִמְלַךְ", "וַעֲשָׂאָן", "שְׁתֵּי", "תְפִיסוֹת.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "הָדָא", "דְתֵימַר", "בְּשֶׁנִּיטְמָא", "בְּשֶׁשִּׁילֶּה", "וּמִשֶּׁקִּיפֶּהּ", "שֶׁכְּבָר", "נִרְאֶה", "לְתוֹרְמָן", "בְּטָהֳרָה.", "אֲבָל", "אִם", "נִיטְמָא", "עַד", "שֶׁלֹּא", "קִיפֶּה", "וְעַד", "שֶׁלֹּא", "שִׁילֶּה", "לֹא", "בְדָא.", "רִבִּי", "טָבִי", "רִבִּי", "יֹאשַׁיָּה", "בְּשֵׁם", "רִבִּי", "יַנַּאי", "הֲלָכָה", "כְרִבִּי", "לִעֶזֶר.", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה", "כְרִבִּי", "לִיעֶזֶר.", "רִבִּי", "הוּנָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה", "אֵין", "הֲלָכָה", "כְרִבִּי", "לִיעֶזֶר.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל", "אֵין", "הֲלָכָה", "כְרִבִּי", "לִיעֶזֶר.", "אָתָא", "עוּבְדָא", "קוֹמֵיהּ", "וְלֹא", "הוֹרֵי", "אָמַר", "תַּרְתֵּיי", "כָּל", "קֳבֵל", "תְּרֵי", "אִינּוּן.", "אָמְרִין", "לֵיהּ", "וְהָא", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "מוֹדֵי.", "אֲפִילוּ", "כֵן", "לֹא", "הוֹרֵי."]

def advantage (a b : Nat) := b < a

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-nahman» then decide ((words.drop 136).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 102).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 160).take 2 = ["בְשֵׁם", "שְׁמוּאֵל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 1).take 2 = ["רִבִּי", "לַעִאיי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 3 = ["מִשּׁוּם", "רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 86).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «rabbi-assi» then decide ((words.drop 89).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rebbi-tebi» then decide ((words.drop 126).take 2 = ["רִבִּי", "טָבִי"]) else
  if p = «yoshiah-reporting-yannai» then decide ((words.drop 128).take 2 = ["רִבִּי", "יֹאשַׁיָּה"]) else
  if p = «rabbi-yannai» then decide ((words.drop 131).take 2 = ["רִבִּי", "יַנַּאי"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 141).take 2 = ["רִבִּי", "הוֹשַׁעְיָה"]) else
  if p = «rav-huna» then decide ((words.drop 145).take 2 = ["רִבִּי", "הוּנָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 148).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 158).take 2 = ["רַב", "יְהוּדָה"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rabbi-ilai-(i)» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rebbi-tebi» = true ∧
     participant «yoshiah-reporting-yannai» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((inPassage «rabbi-yitzhak-b-nahman» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 172).take 5 = ["תַּרְתֵּיי", "כָּל", "קֳבֵל", "תְּרֵי", "אִינּוּן."] ∧
     (words.drop 179).take 6 = ["וְהָא", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "מוֹדֵי."]) ∧
    (a = 2 → b = 2 → advantage (a+1) (b-1) ∧ (a+1)-(b-1) = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold advantage
  omega

theorem consequence (x y : Nat) :
    (participant «rabbi-ilai-(i)» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rebbi-tebi» = true ∧
     participant «yoshiah-reporting-yannai» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((inPassage «rabbi-yitzhak-b-nahman» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 154).take 12 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל", "אֵין", "הֲלָכָה", "כְרִבִּי", "לִיעֶזֶר."] ∧
     (words.drop 185).take 4 = ["אֲפִילוּ", "כֵן", "לֹא", "הוֹרֵי."]) ∧
    (advantage (2+x) (2+y) ↔ y < x)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold advantage
  omega

end Talmud.TwoAgainstTwoAtThePress
