import VerifiedTalmud.Catalog
/-! 5:5:3. Holding other eligibility conditions fixed, Rabbi Meir and Rabbi Yoḥanan the Sandalmaker differ on dedication at the outset for work yet to be done. Even when the trap is set as in Rabbi Abbahu’s report from Rabbi Yoḥanan, meeting that sale condition does not force both positions on future dedication to agree. -/
namespace Talmud.FutureEarningsAndPreparedTrap
open Catalog

def words : List String := ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "אָמַר.", "מַעֲשֵׂה", "יָדַיִם", "בֵּינֵיהוֹן.", "רִבִּי", "מֵאִיר", "אוֹמֵר.", "מַעֲשֵׂה", "יָדַיִים", "רְאוּיִין", "לִקָּדֵשׁ", "מִשָּׁעָה", "רִאשׁוֹנָה.", "רִבִּי", "יוֹחָנָן", "הַסַּנְדְּלָר", "אוֹמֵר.", "אֵין", "מַעֲשֵׂה", "יָדַיִם", "רְאוּיִם", "לִקָּדֵשׁ", "מִשָּׁעָה", "רִאשׁוֹנָה.", "מָה", "שֶׁאִירַשׁ", "מֵאַבָּא", "(הַיּוֹם)", "מָכוּר", "לָךְ.", "מַה", "שֶׁאַעֲלֶה", "בִמְצוּדָתִי", "הַיּוֹם", "מָכוּר", "לָךְ.", "דְּבָרָיו", "קַיָימִין.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "בְּלוֹוֶה", "לְתַכְרִיכֵי", "אָבִיו.", "וְהוּא", "שֶׁיְּהֵא", "חוֹלֶה", "אָבִיו", "אוֹ", "מְסוּכָּן.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "וְהוּא", "שֶׁתְּהֵא", "מְצוּדָה", "פְּרוּשָׂה", "בְפָנָיו.", "וָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אַף", "לְקוֹדֶשׁ", "לֹא", "קָדְשׁוּ.", "לָמָּה.", "מִפְּנֵי", "הַמַּחֲלוֹקֶת.", "רִבִּי", "מֵאִיר", "וְרִבִּי", "יוֹחָנָן", "הַסַּנְדְלָר.", "אוֹמְרִים.", "שַׁנְיָיא", "הִיא", "הֶקְדֵּשׁ", "מְצוּדָה", "שֶׁאֵינָהּ", "מְצוּיָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "לְרִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "נְהִיר", "דַּהֲוִיתוֹן", "אָמְרִין", "אַתְּ", "וְרִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "מָאן", "תַּנֵּי.", "הֶקְדֵּשׁ", "מְצוּדָה", "שֶׁאֵינָהּ", "מְצוּיָה.", "מַחֲלוֹקֶת", "רִבִּי", "מֵאיר", "וְרִבִּי", "יוֹחָנָן", "הַסַּנְדְלָר.", "הָיוּ", "רַעְיוֹן", "רַעְיוֹן", "אִית", "לֵיהּ", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]

def possibleNow (meir future : Bool) := !future || meir
def trapSale (spread : Bool) := spread

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["רִבִּי", "מֵאִיר"]) else
  if p = «rabbi-yohanan-hasandlar» then decide ((words.drop 18).take 3 = ["רִבִּי", "יוֹחָנָן", "הַסַּנְדְּלָר"]) else
  if p = «rabbi-abahu» then decide ((words.drop 43).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 45).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 9 = ["רִבִּי", "מֵאִיר", "אוֹמֵר.", "מַעֲשֵׂה", "יָדַיִים", "רְאוּיִין", "לִקָּדֵשׁ", "מִשָּׁעָה", "רִאשׁוֹנָה."] ∧
     (words.drop 18).take 11 = ["רִבִּי", "יוֹחָנָן", "הַסַּנְדְּלָר", "אוֹמֵר.", "אֵין", "מַעֲשֵׂה", "יָדַיִם", "רְאוּיִם", "לִקָּדֵשׁ", "מִשָּׁעָה", "רִאשׁוֹנָה."]) ∧
    (possibleNow true f ≠ possibleNow false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 62).take 5 = ["וְהוּא", "שֶׁתְּהֵא", "מְצוּדָה", "פְּרוּשָׂה", "בְפָנָיו."] ∧
     (words.drop 73).take 4 = ["אַף", "לְקוֹדֶשׁ", "לֹא", "קָדְשׁוּ."]) ∧
    (trapSale s = true → possibleNow true true ≠ possibleNow false true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FutureEarningsAndPreparedTrap
