import VerifiedTalmud.Catalog
/-! 8:4:2. If both were struck at once he pays nothing beyond the release. If one after the other, he pays for the second. Record the two attributions. -/
namespace Talmud.TeethOneAfterAnother
open Catalog

def words : List String := ["הלכה:", "זֶה", "חוֹמֶר", "בָּאָדָם", "מִבַּשּׁוֹר", "כול׳.", "הַמַּכֶּה", "אָבִיו", "וְאִמּוֹ", "כול׳.", "תַּנֵּי.", "וְהָעֵדִים", "שֶׁאָמְרוּ", "מֵעִידִין", "אָנוּ", "עַל", "פְּלוֹנִי", "שֶׁסִּימָּא", "שְׁתֵּי", "עֵינָיו", "כְּאַחַת.", "שֶׁהִפִּיל", "שְׁתֵּי", "שִׁינָּיו", "כְּאַחַת.", "אֵינוֹ", "נוֹתֵן", "לוֹ", "כְּלוּם.", "זוֹ", "אַחַר", "זוֹ", "יוֹצֵא", "לַחֵירוּת", "בָּרִאשׁוֹנָה", "וְנוֹתֵן", "לוֹ", "דְמֵי", "שְׁנִיָיה.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "זֹאת", "אוֹמֶרֶת", "שָׁמִין", "לַעֲבָדִים", "בּוֹשֶׁת.", "רִבִּי", "לָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הַמַּקְדִּישׁ", "מַעֲשֵׂה", "יְדֵי", "עַצְמוֹ", "כּוּלָּן", "קִידֵּשׁ.", "וְחָזַר", "וְתַנָּא.", "הַמַּקְדִּישׁ", "מַעֲשֵׂה", "יְדֵי", "עַבְדּוֹ", "יוֹצִיא", "לוֹ", "מֵהֶן", "פַּרְנָסָתוֹ", "וְהַשְּׁאָר", "הֶקְדֵּשׁ.", "הָכָא", "אַתְּ", "אָמַר.", "הַשְּׁאָר", "הֶקְדֵּשׁ.", "וְהָכָא", "אַתָּ", "מַר.", "כּוּלּוֹ", "קוֹדֶשׁ.", "אָמַר", "רִבִּי", "אָחָא.", "מְצוּוִּים", "יִשְׂרָאֵל", "לְפַרְנֵס", "בְּנֵי", "חוֹרִין", "יוֹתֵר", "מֵעֲבָדִים.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הַקּוֹטֵעַ", "יְדֵי", "עֶבֶד", "חֲבֵירוֹ", "רַבּוֹ", "נוֹטֵל", "נִזְקוֹ", "צַעֲרוֹ", "רִיפּוּי", "שִׁבְתּוֹ", "בּוֹשְׁתּוֹ.", "וַהֲלָה", "יִתְפַּרְנֵס", "מִן", "הַצְּדָקָה.", "אָמַר", "רִבִּי", "אָחָא.", "מְצוּוִּין", "יִשְׂרָאֵל", "לְפַרְנֵס", "עֲבָדִים", "קִיטָּעִין", "יוֹתֵר", "מִן", "הַשְּׁלֵימִין.", "וְהָא", "רִבִּי", "יוֹחָנָן", "אֲכִיל", "קוֹפַּד", "וִיהִיב", "לְעַבְדֵּיהּ.", "שָׁתֵי", "חֲמָר", "וִיהִיב", "לְעַבְדֵּיהּ.", "וְקָרֵי", "אַנַּפְשֵׁיהּ", "הֲלֹא", "בְּבֶטֶן", "עוֹשֵׂינִי", "עֹשֵׂהוּ.", "אָמְרֵי.", "תַּמָּן", "בְּמִידַּת", "הַדִּין.", "בְּרַם", "הָכָא", "בְּמִידַּת", "רַחֲמִים."]

abbrev paidFor (together : Bool) : Nat := if together then 0 else 1
abbrev source (p : Person) : Option Person := if p = «rabbi-abahu» then some «rabbi-yochanan-b-napacha» else if p = «rabbi-ila-jerusalem» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 39).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 49).take 3 = ["רִבִּי", "לָא", "בְשֵׁם"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 29).take 10 = ["זוֹ", "אַחַר", "זוֹ", "יוֹצֵא", "לַחֵירוּת", "בָּרִאשׁוֹנָה", "וְנוֹתֵן", "לוֹ", "דְמֵי", "שְׁנִיָיה."]) ∧
    (paidFor t = 0 ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 49).take 5 = ["רִבִּי", "לָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) ∧
    (source «rabbi-abahu» = source «rabbi-ila-jerusalem» ∧ source «rabbi-abahu» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeethOneAfterAnother
