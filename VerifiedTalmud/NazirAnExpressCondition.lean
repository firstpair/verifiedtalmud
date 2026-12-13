import VerifiedTalmud.Catalog
/-! 4:3:5. In Rabbi Shimon’s reading an annulment for the first releases the second exactly when the second made her status depend on the first. In the comparison reported by Rabbi Yaakov bar Aḥa, the second woman’s status changes with the first only under the express condition. -/
namespace Talmud.NazirAnExpressCondition
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "רִבִּי", "לָעְזָר", "אוֹמֵר.", "עַד", "שֶׁיֹּאמַר", "שְׁבוּעָה", "בָאַחֲרוֹנָה.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "עַד", "שֶׁיֹּאמַר", "שְׁבוּעָה", "עַל", "כַּל", "אַחַת", "וְאַחַת.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "נִמְצָא", "שֶׁאֵין", "בְּיָדוֹ", "חִטִּים", "פָּטוּר", "עַל", "הַשְּׁאָר.", "אָמַר", "רִבִּי", "אַבָּא.", "אוֹף", "רִבִּי", "יוּדָה", "מוֹדֶה", "בָהּ.", "נִמְצָא", "שֶׁאֵין", "בְּיָדוֹ", "חִיטִּין", "מָהוּ", "שֶׁתָּחוּל", "עָלָיו", "שְׁאָר", "הַמִּינִין.", "חֲבֵרַיָיא", "אָמְרִין.", "לֹא", "חָלָה.", "רִבִּי", "זְעִירָא", "אָמַר.", "חָלָה.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "מַתְנִיתָא", "מְסַיְיעָא", "לַחֲבֵרַיָיא.", "הָאִשָּׁה", "שֶׁנָּדְרָה", "בַנָּזִיר", "וְשָׁ‍מְעָה", "חֲבֵירָתָהּ", "וְאָמְרָה.", "וַאֲנִי.", "וְשָׁמַע", "בַּעֲל", "הָרִאשׁוֹנָה", "וְהֵיפֵר", "לָהּ.", "הָרִאשׁוֹנָה", "מוּתֶּרֶת", "וְהַשְּׁנִיָיה", "אֲסוּרָה.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אִם", "אָמְרָה.", "לֹא", "נִתְכַּוַונְתִּי", "אֶלָּא", "לִהְיוֹת", "כְּמוֹתָהּ", "וּכְיוֹצֵא", "בָהּ.", "אַף", "הִשְּׁנִיָיה", "מוּתֶּרֶת.", "מִפְּנֵי", "שֶׁאָמְרָה.", "לִהְיוֹת", "כְּמוֹתָהּ", "וּכְיוֹצֵא", "בָהּ.", "הָא", "אִם", "לֹא", "אָמְרָה.", "לִהְיוֹת", "כְּמוֹתָהּ", "וּכְיוֹצֵא", "בָהּ.", "הָרִאשׁוֹנָה", "מוּתֶּרֶת", "וְהַשְּׁנִיָיה", "אֲסוּרָה.", "מָה", "אִם", "תַּמָּן", "שֶׁאֵין", "שָׁם", "עִיקַּר", "נְזִירוּת", "אַתְּ", "אוֹמֵר.", "חָלָה.", "כָּאן", "שֶׁיֵּשׁ", "כָּאן", "עִיקַּר", "שְׁבוּעָה", "לֹא", "כָּל", "שֶׁכֵּן.", "מָהוּ", "דְאָמַר", "רִבִּי", "יוֹחָנָן.", "דִּבְרֵי", "רִבִּי", "שִׁמְעוֹן", "נִמְצָא", "שֶׁאֵין", "בְּיָדוֹ", "חִיטִּין", "וּפָטוּר", "עַל", "הַשְּׁאָר.", "בְּמַתְפִּישׂ.", "בְּאוֹמֵר.", "שְׂעוֹרִין", "יְהוּ", "כְּחִיטִּין.", "כּוּסֲמִין", "יְהוּ", "כְּחִיטִּין."]

def secondBound (firstBound express : Bool) := firstBound || !express

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 55).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  false

theorem textualCase (first express : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 83).take 10 = ["לֹא", "נִתְכַּוַונְתִּי", "אֶלָּא", "לִהְיוֹת", "כְּמוֹתָהּ", "וּכְיוֹצֵא", "בָהּ.", "אַף", "הִשְּׁנִיָיה", "מוּתֶּרֶת."]) ∧
    (secondBound first express = false ↔ first = false ∧ express = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases express <;> decide

theorem consequence (express : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 74).take 4 = ["הָרִאשׁוֹנָה", "מוּתֶּרֶת", "וְהַשְּׁנִיָיה", "אֲסוּרָה."]) ∧
    (secondBound true express ≠ secondBound false express ↔ express = true) := by
  refine ⟨by decide, ?_⟩
  cases express <;> decide

end Talmud.NazirAnExpressCondition
