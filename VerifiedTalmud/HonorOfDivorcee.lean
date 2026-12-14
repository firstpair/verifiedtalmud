import VerifiedTalmud.Catalog
/-! 11:3:3. The flags mark his widow and his divorced wife. The teaching puts them on the same footing. The verse is applied to the divorced wife. The story of Rabbi Yose the Galilean that follows illustrates it. -/
namespace Talmud.HonorOfDivorcee
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "כְּשֵׁם", "שֶׁאָדָם", "חַס", "עַל", "כְּבוֹד", "אַלְמָנָתוֹ", "כָּךְ", "חַס", "עַל", "כְּבוֹד", "גְּרוּשָׁתוֹ.", "דְּאָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "מִבְּשָׂרְךָ", "לֹא", "תִתְעַלָּם", "זוֹ", "גְרוּשָׁתוֹ.", "אִיתְּתֵיהּ", "דְּרִבִּי", "יוֹסֵי", "הַגָּלִילִי", "הֲוָות", "מֵעִיקָה", "לֵיהּ", "סַגִּין.", "סְלִיק", "רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "לְגַבֵּיהּ.", "אֲמַר", "לֵיהּ.", "רִבִּי.", "שִׁיבְקָהּ.", "דְּלֵית", "הִיא", "דְאִיקָרָךְ.", "אֲמֵר", "לֵיהּ.", "פּוֹרְנֵה", "רַב", "עָלַי.", "אֲמַר", "לֵיהּ.", "אֲנָא", "יְהִיב", "לָךְ", "פֶרְנֵה", "וְשִׁבְקָהּ.", "יְהַב", "לָיהּ", "פֶרְנֵה", "וּשְׁבָקָהּ.", "אָזְלָה", "וּנְסִיבַת", "לְטֶסוֹרָא", "דְּקַרְתָּא.", "אִיתְנְחַת", "מִן", "נִיכְסוֹי", "וְאִיתְעֲבִיד", "כְּסַגִיא", "נְהוֹרָא", "וַהֲוָת", "מְחַזְּרָא", "לֵיהּ", "עַל", "כָּל", "קַרְתָּא", "וּמַדְבְּרָא", "לֵיהּ.", "חַד", "זְמָן", "חֲזַרְתֵּיהּ", "עַל", "כָּל", "קַרְתָּא", "וְלֹא", "אִיתְיְיהַב", "לֵיהּ", "כְּלוּם.", "אֲמַר", "לָהּ.", "לֵיתּ", "הָכָא", "שְׁכוּנָה", "חוֹרִין.", "אָמְרָה", "לֵיהּ.", "אִית", "הָכָא", "שְׁכוּנָה", "דִמְשַׁבְּקִי.", "וְלֵית", "בְּחֵיילִי", "עֲיַיל", "לֵהּ", "לְתַמָּן.", "שָׁרִי", "חֲבִיט", "לָהּ.", "עָבַר", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "וְשָׁמַע", "קַלוֹן", "מִתְבַּזֵּיי", "בְשׁוּקָא.", "נַסְבּוֹן", "וִיהָבוֹן", "בְּגַו", "חַד", "בֵיתָא", "מִן", "דִידֵיהּ", "וַהֲוָה", "מַסִּיק", "לוֹן", "מְזוֹנִין", "כָּל", "יוֹמִין", "דַּהֲווֹן", "בַּחַיִין.", "עַל", "שֵׁם", "וּמִבְּשָׂרְךָ", "לֹא", "תִתְעַלָּם", "זוֹ", "גְרוּשָׁתוֹ.", "אֲפִילוּ", "כֵן", "אַצִּיתוֹן", "קָלוֹי", "בַלַּיְלִיָּא", "וְשָׁמְעִין", "קֹלָהּ", "אָמְרָה.", "לֹא", "הֲוָה", "טָב", "דַּיָיהּ", "צַעֲרָהּ", "לְבַר", "מִן", "גוּפָהּ", "וְלֹא", "לְגַו", "גּוּפָהּ."]

abbrev cares (widow divorcee : Bool) := widow || divorcee

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 1).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 38).take 2 = ["יוֹסֵי", "הַגָּלִילִי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 46).take 3 = ["לָעְזָר", "בֶּן", "עֲזַרְיָה"]) else
  false

theorem textualCase (w d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 12).take 11 = ["כְּשֵׁם", "שֶׁאָדָם", "חַס", "עַל", "כְּבוֹד", "אַלְמָנָתוֹ", "כָּךְ", "חַס", "עַל", "כְּבוֹד", "גְּרוּשָׁתוֹ."]) ∧
    (cares w d = true ↔ w = true ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 31).take 5 = ["מִבְּשָׂרְךָ", "לֹא", "תִתְעַלָּם", "זוֹ", "גְרוּשָׁתוֹ."]) ∧
    (cares false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HonorOfDivorcee
