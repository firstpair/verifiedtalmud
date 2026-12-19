import VerifiedTalmud.Catalog
/-! 2:2:4–5. Read the apparent negation as inverted speech, as the discussion suggests. For the comparison of predictions use fulfillment for Hillel and all speakers for Shammai. Keep Rabbi Yehuda’s separate reading of the conditional animal offering distinct. In this report take the pair to record an ordinary vow and naziriteship. Shammai affirms both and Hillel denies both. Do not apply the pair to other conditional declarations. -/
namespace Talmud.ConditionalWordsAboutCowAndDoor
open Catalog

def paragraph4 : List String := ["עַד", "שֶׁתַּעֲמוֹד", "הַפָּרָה", "עַד", "שֶׁתִּפְתַּח", "הַדֶּלֶת.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "בֵּית", "שַׁמַּי", "אוֹמְרִים.", "כּוּלָּן", "נְזִירִין.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "אֵינָן", "נְזִירִין", "אֶלָּא", "מִי", "שֶׁלֹּא", "נִתְקַיְימוּ", "דְבָרָיו.", "כֵּינִי", "מַתְנִיתָא.", "מִי", "שֶׁלֹּא", "נִתְקַיְימוּ", "דְבָרָיו.", "לָשׁוֹן", "הֶפֶר", "הוּא.", "דְּלָהּ", "מִלָּה", "קָבְרָת", "בְּרָהּ.", "אֲפִילוּ", "לֹא", "עָמְדָה", "פָּרָה.", "אֶפִילוּ", "לֹא", "נִפְתָּח", "הַדֶּלֶת."]
def paragraph5 : List String := ["בֵּית", "שַׁמַּי", "אוֹמְרִים.", "נָדוּר", "וְנָזוּר.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "אֵינוֹ", "נָדוּר", "וְנָזוּר."]

def words : List String := paragraph4 ++ paragraph5
def context2s2p1 : List String := ["משנה:", "אָמַר", "אָמְרָה", "פָרָה", "זוֹ", "הֲרֵינִי", "נְזִירָה", "אִם", "עוֹמֶדֶת", "אֲנִי.", "אָמַר", "הַדֶּלֶת", "הַזֶּה", "הֲרֵינִי", "נָזִיר", "אִם", "נִפְתָּח", "אֲנִי.", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "נָזִיר", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵינוֹ", "נָזִיר.", "אָמַר", "רִבִּי", "יְהוּדָה", "אַף", "כְּשֶׁאָמְרוּ", "בֵית", "שַׁמַּאי", "לֹא", "אָמְרוּ", "אֶלָּא", "בְאוֹמֵר", "הֲרֵי", "פָרָה", "זוֹ", "קָרְבָּן", "אִם", "עוֹמֶדֶת", "הִיא."]
def accepted (shammai fulfilled : Bool) := shammai || fulfilled
def statusPair (shammai : Bool) := (shammai,shammai)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context2s2p1.drop 28).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 5 = ["בֵּית", "שַׁמַּי", "אוֹמְרִים.", "כּוּלָּן", "נְזִירִין."] ∧
     (words.drop 26).take 7 = ["מִי", "שֶׁלֹּא", "נִתְקַיְימוּ", "דְבָרָיו.", "לָשׁוֹן", "הֶפֶר", "הוּא."]) ∧
    (((context2s2p1.drop 38).take 7 = ["הֲרֵי", "פָרָה", "זוֹ", "קָרְבָּן", "אִם", "עוֹמֶדֶת", "הִיא."]) ∧ (accepted true f ≠ accepted false f ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 45).take 11 = ["בֵּית", "שַׁמַּי", "אוֹמְרִים.", "נָדוּר", "וְנָזוּר.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "אֵינוֹ", "נָדוּר", "וְנָזוּר."]) ∧
    (statusPair true = (true,true) ∧ statusPair false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConditionalWordsAboutCowAndDoor
