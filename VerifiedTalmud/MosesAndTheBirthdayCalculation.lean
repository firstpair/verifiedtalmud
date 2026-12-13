import VerifiedTalmud.Catalog
/-! 3:8:2. In Rabbi Yehoshua ben Levi’s narrative, disrupting the celestial order affects the purported advantage precisely for the people selected on their birthdays. This models the premise of the story. Once the assumed order is disrupted, selecting by birthday cannot change this prediction. No conclusion about a person’s actual fate is needed. -/
namespace Talmud.MosesAndTheBirthdayCalculation
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "יְהוּשֻׁעַ", "בֶֶּן", "לֵוִי", "אָמַר.", "עֲמָלֵק", "כּוֹשְׁפָן", "הָיָה.", "מֶה", "הָיָה", "עוֹשֶׂה.", "הָיָה", "מַעֲמִיד", "בְּנֵי", "אָדָם", "בְּיוֹם", "גֵּינִיסִיָּא", "שֶׁלּוֹ.", "לוֹמַר.", "לֹא", "בִמְהֵרָה", "אָדָם", "נוֹפֵל", "בְּיוֹם", "גֵּינִיסִיָּא", "שֶׁלּוֹ.", "מֶה", "עָשָׂה", "מֹשֶׁה.", "עִירְבֵּב", "אֶת", "הַמַּזָּלוֹת.", "הָדָא", "הוּא", "דִכְתִיב", "שֶׁמֶשׁ", "יָרֵחַ", "עָמַד", "זְבוּלָה", "וגו׳.", "וּכְתִיב", "נָתַן", "תְּהוֹם", "קוֹלוֹ", "רוֹם", "יָדֵיהוּ", "נָשָׂ‍א.", "מֵרוֹם", "יָדֵיהוּ", "נָשָׂ‍א", "נָתַן", "תְּהוֹם", "קוֹלוֹ.", "שְׁמוּאֵל", "אָמַר.", "וְצָבָא", "תִּינָּתֵן", "עַל", "הַתָּמִיד", "בְּפָשַׁע.", "כְפִשְׁעָהּ", "שֶׁלְתוֹרָה.", "וְתַשְׁלֵךְ", "אֱמֶת", "אַרְצָה.", "אֵימָתַי", "שֶׁיִּשְׂרָאֵל", "מַשְׁלִיכִין", "דִּבְרֵי", "תוֹרָה", "לָאָרֶץ", "הַמַּלְכוּת", "הָ‍רְשָׁעָה", "הַזֹּאת", "גוֹזֶרֶת", "וּמַצְלַחַת.", "מַה", "טַעַם.", "וְתַשְׁלֵךְ", "אֱמֶת", "אַרְצָה", "וְעָשְׂתָה", "וְהִצְלִ‍יחָה.", "וְאֵין", "אֱמֶת", "אֶלָּא", "תוֹרָה.", "הֵיךְ", "מַה", "דְאַתְּ", "אָמַר", "אֱמֶת", "קְנֵה", "וְאַל", "תִּמְכּוֹר", "חָכְמָה", "וּמוּסָר", "וּבִינָ‍ה.", "אָמַר", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי.", "זָנַח", "יִשְׂרָאֵל", "טוֹב", "אוֹיֵב", "יִרְדְּפ‍וֹ.", "וְאֵין", "טוֹב", "אֶלָּא", "תוֹרָה.", "הֵיךְ", "מַה", "דְאַתְּ", "אָמַר", "כִּי", "לֶקַח", "טוֹב", "נָתַתִּי", "לָכֶם", "תּ‍וֹרָתִי", "אַל", "תַּעֲזוֹבוּ."]

def predictedAdvantage (birthday orderIntact : Bool) := birthday && orderIntact

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 4 = ["רִבִּי", "יְהוּשֻׁעַ", "בֶֶּן", "לֵוִי"]) else
  if p = «moses» then decide ((words.drop 29).take 1 = ["מֹשֶׁה."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «moses» = true ∧
     (words.drop 12).take 7 = ["הָיָה", "מַעֲמִיד", "בְּנֵי", "אָדָם", "בְּיוֹם", "גֵּינִיסִיָּא", "שֶׁלּוֹ."] ∧
     (words.drop 27).take 6 = ["מֶה", "עָשָׂה", "מֹשֶׁה.", "עִירְבֵּב", "אֶת", "הַמַּזָּלוֹת."]) ∧
    (predictedAdvantage b true ≠ predictedAdvantage b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «moses» = true ∧
     (words.drop 20).take 7 = ["לֹא", "בִמְהֵרָה", "אָדָם", "נוֹפֵל", "בְּיוֹם", "גֵּינִיסִיָּא", "שֶׁלּוֹ."] ∧
     (words.drop 30).take 3 = ["עִירְבֵּב", "אֶת", "הַמַּזָּלוֹת."]) ∧
    (predictedAdvantage true o = predictedAdvantage false o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MosesAndTheBirthdayCalculation
