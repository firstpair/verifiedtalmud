import VerifiedTalmud.Catalog
/-! 2:1:4. Locate each of the six quoted openings in this paragraph. The fifth and sixth start at different positions, and the sixth, addressed to Saul, is the last in textual order. The remark that Rabbi wept appears after the first opening. Exactly five of the six identified openings follow it. The introductory quotation therefore belongs in the count. -/
namespace Talmud.SamuelAndTheSixReadingsThatMovedRabbi
open Catalog

def words : List String := ["כִּי", "הִנֵּה", "יוֹצֵר", "הָרִים", "וגו׳.", "זֶה", "אֶחָד", "מִשִּׁשָּׁה", "מִקְרִיּוֹת", "שֶׁהָיָה", "רִבִּי", "קוֹרֵא", "אוֹתָן", "ובוֹכֶה.", "בַּקְּשׁוּ", "אֶת", "יי", "כָּל", "עַנְוֵי", "הָאָרֶץ", "וגו׳.", "שִׂנְאוּ", "רָע", "וְאֶהֱבוּ", "טוֹב", "וגו׳.", "יִתֵּן", "בֶּעָפָר", "פִּיהוּ", "וגו׳.", "כִּי", "אֶת", "כָּל", "הַמַּעֲשֶׂה", "וגו׳.", "וַיֹּאמֶר", "שְׁמוּאֵל", "אֶל", "שָׁאוּל", "לָמָּה", "הִרְגַּזְתַּנִי", "וגו׳.", "אָמַר", "לוֹ.", "לֹא", "הָיָה", "לָךְ", "לְהַרְגִּיז", "אֶת", "בּוֹרְאֲךָ", "אֶלָּא", "בִי.", "עֲשִׂיתָנִי", "עֲבוֹדָה", "זָרָה", "שֶׁלָּךְ.", "אֵין", "אַתְּ", "יוֹדֵעַ.", "כְּשֵׁם", "שֶׁנִּפְרָעִין", "מִן", "הָעוֹבֵד", "כָּךְ", "נִפְרָעִין", "מִן", "הַנֶּעֱבַד.", "וְלֹא", "עוֹד", "אֶלָּא", "שֶׁהָיִיתִי", "סָבוּר", "שֶׁהוּא", "יוֹם", "הַדִּין", "וְנִתְיָירֵאתִי.", "וַהֲרֵי", "דְבָרִים", "קַל", "וָחוֹמֶר.", "מָה", "אִם", "שֵׁמוּאֵל", "רַבָּן", "שֶׁלְנְבִיאִים.", "שֶׁכָּתוּב", "בּוֹ", "וַיֵּדַע", "כָּל", "יִשְׂרָאֵל", "מִדָּן", "וְעַד", "בְּאֵר", "שָׁבַע", "וגו׳.", "נִתְיָירֵא", "מִיּוֹם", "הַדִּין.", "אָנוּ", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה.", "וְהָדֵין", "כִּי", "הִנֵּה", "יוֹצֵר", "הָרִים", "וּבוֹרֵא", "רוּחַ", "וגו׳.", "אֲפִילוּ", "דְבָרִים", "שֶׁאֵין", "בָּהֶן", "חֵט", "נִכְתָּבִין", "לְאָדָם", "עֵל", "פִּינַקְסוֹ.", "וּמִי", "מַגִּיד", "לָאָדָם.", "הֲבָל", "הַיּוֹצֵא", "מִפִּיו.", "רִבִּי", "חַגַּיי", "בְשֵׁם", "רִבִּי", "יַעֲבֵץ.", "יוֹצֵר", "הָרִים", "וּבוֹרֵא", "רוּחַ.", "רִבִּי", "חַגַּיי", "בְשֵׁם", "רִבִּי", "יַעֲבֵץ.", "אִילֵּין", "צִיפָּארֵיי.", "תּוֹהוּ", "חוֹשֵׁךְ", "וְאֲפֵילָה."]

def starts : List Nat := [0, 14, 21, 26, 30, 35]

def inPassage (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((words.drop 36).take 1 = ["שְׁמוּאֵל"]) else
  if p = «king-saul» then decide ((words.drop 38).take 1 = ["שָׁאוּל"]) else
  false

theorem textualCase  :
    (inPassage «samuel-(prophet)» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 5).take 4 = ["זֶה", "אֶחָד", "מִשִּׁשָּׁה", "מִקְרִיּוֹת"] ∧
     (words.drop 0).take 4 = ["כִּי", "הִנֵּה", "יוֹצֵר", "הָרִים"] ∧
     (words.drop 14).take 3 = ["בַּקְּשׁוּ", "אֶת", "יי"] ∧
     (words.drop 21).take 4 = ["שִׂנְאוּ", "רָע", "וְאֶהֱבוּ", "טוֹב"] ∧
     (words.drop 26).take 3 = ["יִתֵּן", "בֶּעָפָר", "פִּיהוּ"] ∧
     (words.drop 30).take 4 = ["כִּי", "אֶת", "כָּל", "הַמַּעֲשֶׂה"] ∧
     (words.drop 35).take 4 = ["וַיֹּאמֶר", "שְׁמוּאֵל", "אֶל", "שָׁאוּל"]) ∧
    (starts.length = 6 ∧ starts.Pairwise (· < ·) ∧ starts.getLast? = some 35) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «samuel-(prophet)» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 9).take 5 = ["שֶׁהָיָה", "רִבִּי", "קוֹרֵא", "אוֹתָן", "ובוֹכֶה."] ∧
     (words.drop 39).take 3 = ["לָמָּה", "הִרְגַּזְתַּנִי", "וגו׳."]) ∧
    ((starts.filter fun i => i > 13).length = 5 ∧ starts.head? = some 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SamuelAndTheSixReadingsThatMovedRabbi
