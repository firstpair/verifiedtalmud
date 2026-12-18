import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6:1:6. Model the reported dispute as counting the applicable grounds singly or jointly. A difference occurs exactly when both apply. No ruling is inferred for other legal categories. Once the combined answer is positive, it still takes the additional information that both grounds apply to recover the separate count. This expresses the difference of one in the disputed case. -/
namespace Talmud.YohananAndTheCountingOfSeparateGrounds
open Catalog

def words : List String := ["אַזְהָרָה", "לָאוֹכֵל", "נְבֵילוֹת", "מְנַיִין.", "לא", "תֹאכְלוּ", "כָּל", "נְבֵילָה.", "עַד", "כְּדוֹן", "נְבֵילָה.", "טְרֵיפָה", "מְנַיִין.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "נְבֵילָה", "וְכָל", "נְבֵילָה.", "לְרַבּוֹת", "הַטְּרֵיפָה.", "הָאוֹכֵל", "אֵבֶר", "מִן", "הַחַי", "מִטְּרֵיפָה.", "רִבִּי", "יָסָא", "אָמַר.", "אִיתְפַּלְּגוֹן", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "חַיָיב", "שְׁתַּיִם.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "מַה", "טַעֲמָא", "דְּרִבִּי", "יוֹחָנָן.", "לא", "תֹאכַל", "כָּל", "נְבֵילָה.", "וְלֹא", "תֹאכַל", "הַנֶּפֶשׁ", "עִם", "הַבָּשָׂר.", "מַה", "טַעֲמָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אָמְרֵי", "חֲבֵרִין", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "אַתְיָיא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּהָדָא", "דְתַנֵּי", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב.", "וּבָשָׂר", "בַּשָּׂדֶה", "טְרֵיפָה", "לֹא", "תֹאכֵלוּ.", "אַל", "תְּהֵא", "תוֹלֵשׁ", "וְאוֹכֵל", "מִן", "הַבְּהֵמָה", "כְּדֵרֵךְ", "שֶׁאַתָּה", "תוֹלֵשׁ", "מֵהַקַּרְקַע", "וְאוֹכֵל.", "מַה", "טַעֲמָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "חֲבֵרַיֵיה", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "לא", "סָבַר", "בִּטְרֵיפָה", "כְּרִבִּי", "יוֹחָנָן.", "אִין", "יִסְבּוֹר", "כֵּן", "שֶׁיְּהֵא", "חַיָיב", "שְׁתַּיִם.", "אָמַר", "לוֹן.", "אֲפִילוּ", "דְיִסְבּוֹר", "כֵּן", "לֹא", "יְהֵא", "חַיָיב", "אֶלָּא", "אַחַת.", "שָׁנְיָיא", "הִיא", "שֶׁחָזַר", "וְכָלַל.", "הָתִיבוֹן.", "חֵלֶב", "לֹא", "תֹאכֵלוּ.", "וְדָם", "לֹא", "תֹאכֵלוּ.", "וּכְתִיב", "כָּל", "חֵלֶב", "וְכָל", "דָּם", "לֹא", "תֹאכְלוּ.", "מֵעַתָּה", "מִכֵּיוָן", "שֶׁחָזַר", "וְכָלַל", "לֹא", "יְהֵא", "חַיָיב", "אֶלָּא", "אַחַת.", "אָמַר", "לוֹן.", "אִילּוּ", "הָיָה", "כָתוּב", "חֵלֶב", "וְדָם", "יְאוּת.", "לֵית", "כְּתִיב", "אֶלָּא", "כָּל", "חֵלֶב", "וְכָל", "דָּם.", "לְחַיֵיב", "עַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ", "וְעַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ.", "וְהָא", "כְתִיב", "וְכָל", "מִשְׁרַת", "עֲנָבִים", "לֹא", "יִשְׁתֶּה.", "וּכְתִיב", "מֵחַרְצַנִּים", "וְעַד", "זָג", "לֹא", "יֹאכֵל.", "מֵעַתָּה", "מִכֵּיוָן", "שֶׁחָזַר", "וְכָלַל", "לֹא", "יְהֵא", "חַיָיב", "אֶלָּא", "אַחַת.", "אָמַר", "לוֹן.", "אִילּוּ", "הֲוָה", "כָתוּב", "מֵחַרְצַנִּים", "וְזָג", "יְאוּת.", "לֵית", "כְּתִיב", "אֶלָּא", "מֵחַרְצַנִּים", "וְעַד", "זָג.", "לְחַיֵיב", "עַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ", "וְעַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ."]

def distinct (a b : Bool) := a.toNat + b.toNat
def together (a b : Bool) := (a || b).toNat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 32).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 26).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 70).take 4 = ["חֲבֵרִין", "קוֹמֵי", "רִבִּי", "יוֹסֵי."]) else
  if p = «eliezer-ben-yaakov-torn-animal» then decide ((words.drop 81).take 4 = ["רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב."]) else
  false

theorem textualCase (a b : Bool) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «eliezer-ben-yaakov-torn-animal» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 36).take 5 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "חַיָיב", "שְׁתַּיִם."] ∧
     (words.drop 41).take 9 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת."]) ∧
    (distinct a b ≠ together a b ↔ a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (participant «rabbi-assi» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «eliezer-ben-yaakov-torn-animal» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 148).take 4 = ["כָּל", "חֵלֶב", "וְכָל", "דָּם"] ∧
     (words.drop 178).take 9 = ["לְחַיֵיב", "עַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ", "וְעַל", "זֶה", "בִּפְנֵי", "עַצְמוֹ."] ∧
     (words.drop 195).take 3 = ["מֵחַרְצַנִּים", "וְעַד", "זָג"]) ∧
    (distinct a b = together a b + (a && b).toNat)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YohananAndTheCountingOfSeparateGrounds
