import VerifiedTalmud.Catalog
/-! 2:9:2. Take a single reading without translation in a new scroll. Test these bounds alone, leaving the earlier mishna’s further restriction on joint reading separate. Three columns are allowed by this test, three readers are excluded. Apply the stated risks of blackening and thinning to the metals eligible for upkeep. The other vessels awaiting Elijah in the preceding mishna are outside this test. Use the common thirty-day interval for a new scroll and for shaking out the deposited garment. Leave the twelve-month interval for old scrolls in its original calendar units. -/
namespace Talmud.ConservingEntrustedGoods
open Catalog

def words : List String := ["הלכה:", "מָצָא", "סְפָרִים", "כול׳.", "תַּנֵּי.", "מָצָא", "סְפָרִים", "קוֹרֵא", "בָהֶן", "אַחַת", "לִל̇", "יוֹם.", "אִם", "אֵינוֹ", "יוֹדֵעַ", "לִקְרוֹת", "גּוֹלְלָן.", "וְלֹא", "יִקְרָא", "פָּרָשָׁה", "וִישַׁנֶּה.", "וְלֹא", "יִקְרָא", "פָּרָשָׁה", "וִיתַרְגֵּם.", "וְלֹא", "יִפְתַּח", "בּוֹ", "יוֹתֵר", "מִג̇", "דַּפִּין.", "וְלֹא", "יִקְרוּ", "בּוֹ", "ג̇", "בְּכֶרֶךְ", "אֶחָד.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים.", "בַּחֲדָשִׁים.", "אֲבָל", "בִּישֵׁינִים", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ.", "כְּלֵי", "כֶסֶף", "מִשְׁתַּמֵּשׁ", "בָּהֶן", "בְּצוֹנִין", "אֲבָל", "לֹא", "בְחַמִּין", "מִפְּנֵי", "שֶׁמַּשְׁחִירָן.", "כְּלֵי", "נְחוֹשֶׁת", "מִשְׁתַּמֵּשׁ", "בָּהֶן", "בַּחַמִּין", "אֲבָל", "לֹא", "עַל", "יְדֵי", "הָאוֹר", "מִפְּנֵי", "שֶׁמַּפְחִיתָן.", "מַגְרֵיפוֹת", "וְקַרְדּוּמוֹת", "מִשְׁתַּמֵּשׁ", "בָּהֶן", "בְּרַךְ", "אֲבָל", "לֹא", "בְקָשֶׁה.", "מַגְרֵיפָה", "מְקַבֵּל", "בָּהּ", "אֶת", "הַטִּיט", "וּמַדִּיחָהּ", "וּמַנִּיחָהּ", "בִּמְקוֹמָהּ.", "קוֹרְדּוֹם", "מְבַקֵּעַ", "בּוֹ", "עֵצִים", "אֲבָל", "לֹא", "צִינִּים", "וַעֲצֵי", "זַיִת.", "כְּשֵׁם", "שֶׁאַתְּ", "אוֹמֵר", "בְּמוֹצֵא", "כָּךְ", "אַתָּה", "אוֹמֵר", "בְּמַפְקִיד.", "הַמַּפְקיד", "כְּסוּת", "אֵצֶל", "חֲבֵירוֹ", "מְנָעֲרָהּ", "אַחַת", "לִל̇", "יוֹם.", "וְאִם", "הָיתָה", "מְרוּבָּה", "גּוֹבֶה", "שְׂכָרוֹ", "מִמֶּנָּהּ."]
def context2s9p1 : List String := ["משנה:", "מָצָא", "סְפָרִים", "קוֹרֵא", "בָהֶן", "אַחַת", "לִשְׁלֹשִׁים", "יוֹם", "וְאִם", "אֵינוֹ", "יוֹדֵעַ", "לִקְרוֹת", "גּוֹלְלָן.", "אֲבָל", "לֹא", "יִלְמוֹד", "בָּהֶן", "בַּתְּחִילָּה", "וְלֹא", "יִקְרָא", "אַחֵר", "עִמּוֹ.", "מָצָא", "כְּסוּת", "מְנַעֲרָהּ", "אַחַת", "לִשְׁלֹשִׁים", "יוֹם", "וְשׁוֹטְחָהּ", "לְצָרְכָּהּ", "אֲבָל", "לֹא", "לִכְבוֹדוֹ.", "כְּלֵי", "כֶסֶף", "וּכְלֵי", "נְחוֹשֶׁת", "מִשְׁתַּמֵּשׁ", "בָּהֶן", "לְצָרְכָן", "אֲבָל", "לֹא", "לְשָׁחֳקָן.", "כְּלֵי", "זָהָב", "וּכְלֵי", "זְכוּכִית", "לֹא", "יִגַּע", "בָּהֶן", "עַד", "שֶׁיָּבוֹא", "אֵלִיָּהוּ.", "מָצָא", "שַׂק", "אוֹ", "קוּפָּה", "וְכָל", "דָּבָר", "שֶׁאֵין", "דַּרְכּוֹ", "לִיטּוֹל", "הֲרֵי", "זֶה", "לֹא", "יִטּוֹל."]


def opening (columns readers : Nat) (again translates : Bool) :=
  columns ≤ 3 ∧ readers < 3 ∧ again = false ∧ translates = false
def usable (silver hot flame : Bool) :=
  if silver then !hot else !flame
def nextCare (last : Nat) := last + 30

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((context2s9p1.drop 50).take 3 = ["עַד", "שֶׁיָּבוֹא", "אֵלִיָּהוּ."]) else
  false

theorem carefulReading (n : Nat) :
    ((words.drop 17).take 4 = ["וְלֹא", "יִקְרָא", "פָּרָשָׁה", "וִישַׁנֶּה."] ∧
     (words.drop 21).take 4 = ["וְלֹא", "יִקְרָא", "פָּרָשָׁה", "וִיתַרְגֵּם."] ∧
     (words.drop 25).take 12 = ["וְלֹא", "יִפְתַּח", "בּוֹ", "יוֹתֵר", "מִג̇", "דַּפִּין.", "וְלֹא", "יִקְרוּ", "בּוֹ", "ג̇", "בְּכֶרֶךְ", "אֶחָד."]) ∧
    ((opening n 2 false false ∧ ¬ opening 2 n false false) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  simp [opening] <;> omega

theorem vesselCare (h f : Bool) :
    (inPassage «elijah» = true ∧
     (context2s9p1.drop 33).take 7 = ["כְּלֵי", "כֶסֶף", "וּכְלֵי", "נְחוֹשֶׁת", "מִשְׁתַּמֵּשׁ", "בָּהֶן", "לְצָרְכָן"] ∧
     (words.drop 46).take 8 = ["כְּלֵי", "כֶסֶף", "מִשְׁתַּמֵּשׁ", "בָּהֶן", "בְּצוֹנִין", "אֲבָל", "לֹא", "בְחַמִּין"] ∧
     (words.drop 56).take 10 = ["כְּלֵי", "נְחוֹשֶׁת", "מִשְׁתַּמֵּשׁ", "בָּהֶן", "בַּחַמִּין", "אֲבָל", "לֹא", "עַל", "יְדֵי", "הָאוֹר"]) ∧
    ((usable false h f = true ∧ usable true h f = false) ↔ h = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem intervals (d : Nat) :
    ((words.drop 7).take 5 = ["קוֹרֵא", "בָהֶן", "אַחַת", "לִל̇", "יוֹם."] ∧
     (words.drop 41).take 5 = ["אֲבָל", "בִּישֵׁינִים", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ."] ∧
     (words.drop 93).take 8 = ["כְּשֵׁם", "שֶׁאַתְּ", "אוֹמֵר", "בְּמוֹצֵא", "כָּךְ", "אַתָּה", "אוֹמֵר", "בְּמַפְקִיד."] ∧
     (words.drop 101).take 8 = ["הַמַּפְקיד", "כְּסוּת", "אֵצֶל", "חֲבֵירוֹ", "מְנָעֲרָהּ", "אַחַת", "לִל̇", "יוֹם."]) ∧
    (nextCare (nextCare d) = d + 60 ∧ nextCare d < nextCare (nextCare d)) := by
  refine ⟨by decide, ?_⟩
  unfold nextCare
  omega

end Talmud.ConservingEntrustedGoods
