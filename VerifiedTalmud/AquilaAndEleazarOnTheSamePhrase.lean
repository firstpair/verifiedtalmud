import VerifiedTalmud.Catalog
/-! 1:1:32. Both reports are transmitted in Yoḥanan’s name. Compare the four words of the lemma and the three words of the gloss, including the reader’s pointing. The two illustrative phrases differ. This textual agreement on the gloss leaves the opening legal question unresolved. -/
namespace Talmud.AquilaAndEleazarOnTheSamePhrase
open Catalog

def words : List String := ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "בְּעָא.", "שִׁפְחָה", "חֲרוּפָה", "בַּמֶּה", "הִיא", "קוֹנָה", "אֶת", "עַצְמָהּ", "לְפוֹטְרָהּ", "מִן", "הַמַּלְקוּת", "וְלָבֹא", "עָלֶיהָ", "מִן", "הָאָשָׁם.", "פְּשִׁיטָא", "שֶׁאֵינָהּ", "יוֹצְאָה", "בַּגֵּט.", "דְּאָמַר", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מִי", "שֶׁחֶצְיוֹ", "עֶבֶד", "וְחֶצְיוֹ", "בֶּן", "חוֹרִין.", "קִידֵּשׁ", "אִשָּׁה", "אֵין", "חוֹשְׁשִׁין", "לְקִידּוּשָׁיו.", "וְדִכְְוָותָה", "גֵּירַשׁ", "אִשָּׁה", "אֵין", "חוֹשְׁשִׁין", "לְגֵירוּשָׁיו.", "פְּשִׁיטָא", "שֶׁהִיא", "יוֹצְאָה", "בַּגֵּט", "מִיהָא", "(דְּאָמַר", "רִבִּי", "חִיָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מִי", "שֶׁחֶצְיוֹ", "עֶבֶד", "וְחֶצְיוֹ", "בֶּן", "חוֹרִין", "וְקִידֵּשׁ", "אִשָּׁה", "אֵין", "חוֹשְׁשִׁין", "לְקִידּוּשָׁיו.", "וְדִכְוָותָה", "גֵּירַשׁ", "אֵין", "חוֹשְׁשִׁין", "לְגֵירוּשָׁיו.", "פְּשִׁיטָא", "שֶׁהִיא", "יוֹצְאָה", "בַּגֵּט", "מִיהָא)", "דְּאָמַר", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "תִּירְגֵּם", "עֲקִילַס", "הַגֵּר", "לִפְנֵי", "רִבִּי", "עֲקִיבָה.", "וְהִיא", "שִׁפְחָה", "נֶחֱרֶפֶת", "לְאִישׁ.", "בִּכְתוּשָׁה", "לִפְנֵי", "אִישׁ.", "כְּמַה", "דְאַתְּ", "אָמַר", "וַתִּשְׁטַח", "עָלָיו", "הָרִיפוֹת.", "אָמַר", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כֵּן", "פֵּירְשָׁהּ", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "לִפְנֵי", "חֲכָמִים.", "וְהִיא", "שִׁפְחָה", "נֶחֱרֶפֶת", "לְאִישׁ.", "בִּכְתוּשָׁה", "לִפְנֵי", "אִישׁ.", "כְּמַה", "דְתֵימַר", "בְּתוֹךְ", "הָרִיפוֹת", "בָּעֱלִי."]

abbrev aquila1221 := (words.drop 91).take 7
abbrev eleazar1221 := (words.drop 118).take 7
abbrev examples1221 := ((words.drop 101).take 3,(words.drop 127).take 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 83).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «aquilas» then decide ((words.drop 86).take 2 = ["עֲקִילַס", "הַגֵּר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 89).take 2 = ["רִבִּי", "עֲקִיבָה."]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 112).take 4 = ["רִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «aquilas» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 85).take 6 = ["תִּירְגֵּם", "עֲקִילַס", "הַגֵּר", "לִפְנֵי", "רִבִּי", "עֲקִיבָה."] ∧
     (words.drop 110).take 8 = ["כֵּן", "פֵּירְשָׁהּ", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "לִפְנֵי", "חֲכָמִים."]) ∧
    (aquila1221.length = 7 ∧ aquila1221 = eleazar1221 ∧ «aquilas» ≠ «rabbi-elazar-b-shimon») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «aquilas» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 101).take 3 = ["וַתִּשְׁטַח", "עָלָיו", "הָרִיפוֹת."] ∧
     (words.drop 127).take 3 = ["בְּתוֹךְ", "הָרִיפוֹת", "בָּעֱלִי."]) ∧
    (aquila1221.drop 4 = eleazar1221.drop 4 ∧ examples1221.1 ≠ examples1221.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AquilaAndEleazarOnTheSamePhrase
