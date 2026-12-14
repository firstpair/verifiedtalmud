import VerifiedTalmud.Catalog
/-! 5:5:4. A true flag marks dedication of the slave himself and a false flag dedication of his handiwork. Count the four payments Rabbi Yoḥanan lists. -/
namespace Talmud.DedicatedSlaveHandiwork
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בְעָא.", "הַמַּקְדִּישׁ", "מַעֲשֵׂה", "יְדֵי", "עַבְדּוֹ", "וְהָיָה", "צַיָיד", "מָהוּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הַמַּקְדִּישׁ", "אֶת", "עַבְדּוֹ", "הוּא", "קוֹדֶשׁ", "וּמַעֲשֵׂה", "יָדָיו", "חוּלִין.", "מַעֲשֵׂה", "יְדֵי", "עַבְדּוֹ", "הוּא", "חוּלִין", "וּמַעֲשֵׂה", "יָדָיו", "הֶקְדֵּשׁ.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הַקּוֹטֵעַ", "יְדֵי", "עַבְדּוֹ", "שֶׁלַּחֲבֵירוֹ", "רַבּוֹ", "נוֹטֵל", "נִזְקוֹ", "צַעֲרוֹ", "בּוֹשְתּוֹ", "וּפְגָמוֹ", "וַהֲלָהּ", "יֵצֵא", "וְיִתְפַּרְנֵס", "בַּצְּדָקָה.", "וְהָא", "תַנֵּי.", "הַמַּקְדִּישׁ", "אֶת", "עַבְדּוֹ", "יוֹצִא", "הוּא", "לְפַרְנָסָה", "מֵהוּ", "וְהַשְּׁאָר", "קוֹדֶשׁ.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "לֹא", "עַל", "דַּעְתּוֹ", "שֶׁיָּמוּת.", "[", "]", "יוֹתֵר", "מִן", "הָעֲבָדִים.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הַקּוֹטֵעַ", "יְדֵי", "עַבְדּוֹ", "שֶׁלַּחֲבֵירוֹ", "רַבּוֹ", "נוֹטֵל", "נִזְקוֹ", "צַעֲרוֹ", "בּוֹשְתּוֹ", "וּפְגָמוֹ", "וַהֲלָהּ", "יֵצֵא", "וְיִתְפַּרְנֵס", "בַּצְּדָקָה.", "רַבָּנִין", "דְּקַיסָרִין", "בְשֵׁם", "רִבִּי", "אָחָא.", "מְצוּוִּין", "יִשְׂרָאֵל", "לְפַרְנֵס", "קִיטָּעִין", "אֲפִילוּ", "עֲבָדִים.", "רִבִּי", "יוֹחָנָן", "מִן", "כַּל", "מַה", "דַהֲוָה", "אֲכִיל", "יְהִיב", "לְעַבְדֵּיהּ.", "וַהֲוָה", "קְרֵי", "עֲלוֹהִי", "הֲלֹא", "בַבֶּטֶן", "עוֹשֵׂנִי", "עָשָׂהוּ", "וַיְכוּנֶנּוּ", "בָּרֶחֶם", "אֶחָד."]

abbrev slaveSacred (dedicatedSlave : Bool) := dedicatedSlave
abbrev workSacred (dedicatedSlave : Bool) := !dedicatedSlave

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 8 = ["הַמַּקְדִּישׁ", "אֶת", "עַבְדּוֹ", "הוּא", "קוֹדֶשׁ", "וּמַעֲשֵׂה", "יָדָיו", "חוּלִין."] ∧
     (words.drop 21).take 8 = ["מַעֲשֵׂה", "יְדֵי", "עַבְדּוֹ", "הוּא", "חוּלִין", "וּמַעֲשֵׂה", "יָדָיו", "הֶקְדֵּשׁ."]) ∧
    (slaveSacred d ≠ workSacred d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (k : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 6 = ["רַבּוֹ", "נוֹטֵל", "נִזְקוֹ", "צַעֲרוֹ", "בּוֹשְתּוֹ", "וּפְגָמוֹ"]) ∧
    (k = 4 → k - 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DedicatedSlaveHandiwork
