import VerifiedTalmud.Catalog
/-! 2:2:1–2, 2:2:3, 2:2:4. Distinguish whether the person is bound from whether the item is a bed. The priest remains bound. A bench is the counterexample to inferring a personal exemption. Represent one hour by sixty equal units on a single time line. Compare the planned or actual departure with recitation. The proposed reconciliation allows one estimate to differ from the other. Hold participation fixed after the separate distinction Yehuda draws concerning mourners. Compare the two reported scopes of interruption, leaving the different days in the closing explanation distinct. -/
namespace Talmud.BenchProcessionAndPrayer
open Catalog

def paragraph1 : List String := ["משנה:", "וּכְשֶׁהוּא", "מְנַחֵם", "אֵת", "אֲחֵרִים", "דֶּרֶךְ", "כָּל", "הָעָם", "עוֹבְרִין", "בְּזֶה", "אַחַר", "זֶה", "וְהַמְמוּנֶה", "מְמַצְּעוֹ", "בֵּינוֹ", "לְבֵין", "הָעָם.", "כְּשֶׁהוּא", "מִתְנַחֵם", "מֵאֲחֵרִים", "כָּל", "הָעָם", "אוֹמְרִים", "לוֹ", "אָנוּ", "כַּפָּרָתוֹ", "וְהוּא", "אוֹמֵר", "לָהֶן", "הִתְבָּרְכוּ", "מִן", "הַשָּׁמַיִם.", "וּכְשֶׁמַּבְרִין", "אוֹתוֹ", "כָּל", "הָעָם", "מְסוּבִּין", "עַל", "הָאָרֶץ", "וְהוּא", "מֵיסֵב", "עַל", "הַסַּפְסָל:"]
def paragraph2 : List String := ["הלכה:", "וּכְשֶׁהוּא", "מְנַחֵם", "אֶת", "אֲחֵרִים", "כול׳.", "הָדָא", "אָמְרָה.", "סַפְסָל", "אֵין", "בּוֹ", "מִשּׁוּם", "כְּפִיַית", "הַמִּיטָּה.", "כֹּהֵן", "גָּדוֹל", "חַיָיב", "בִּכְפִיַית", "הַמִּיטָּה."]
def paragraph3 : List String := ["תַּנֵּי", "אֵין", "מוֹצִיאִין", "אֶת", "הַמֵּת", "סָמוּךְ", "לְקִרְיַת", "שְׁמַע", "אֶלָּא", "אִם", "כֵּן", "הִקְדִּימוּ", "שָׁעָה", "אַחַת", "אוֹ", "אִיחֲרוּ", "שָׁעָה", "אַחַת", "כְּדֵי", "שֶׁיִּקְרְאוּ", "וְיִתְפַּלְלוּ.", "וְהָתַנִּינָן", "קָבְרוּ", "אֶת", "הַמֵּת", "וְחָזְרוּ.", "תִּיפְתָּר", "בְּאִינּוּן", "דַּהֲווֹן", "סָבְרִין", "דְּאִית", "בָּהּ", "עֹנָה", "וְלֵית", "בָּהּ", "עֹנָה."]
def paragraph4 : List String := ["תַּנֵּי", "הַהֶסְפֵּד", "וְכָל", "הָעֲסוּקִין", "בָּהֶסְפֵּד", "מַפְסִיקִין", "לְקִרְיַת", "שְׁמַע", "וְלֹא", "לִתְפִילָּה.", "מַעֲשֶׂה", "הָיָה", "וְהִפְסִיקוּ", "רַבּוֹתֵינוּ", "לְקִרְיַת", "שְׁמַע", "וְלִתְפִילָּה.", "וְהָתַנִּינָן", "אִם", "יְכוֹלִין", "לְהַתְחִיל", "וְלִגְמוֹר.", "מַתְנִיתָא", "בְיוֹם", "רִאשׁוֹן.", "מַה", "דְתַנֵּי", "בְּיוֹם", "שֵׁינִי."]
def context2s2p6 : List String := ["תַּנֵּי", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "הָיוּ", "כוּלָּן", "עומְדִין", "בְּשׁוּרָה.", "מִשּׁוּם", "כָּבוֹד", "חַיָיבִין.", "מִשּׁוּם", "אֵבֶל", "פְּטוּרִין.", "יָרְדוּ", "לְסֶפֶד.", "הָרוֹאִין", "פָּנִים", "פְּטוּרִין.", "וְשֶׁאֵין", "רוֹאִין", "פָּנִים", "חַיָיבִין.", "וְהָדָא", "דְתַנִּינָן.", "כְּשֶׁמְנַחֵם", "אֲחֵרִים", "כָּל", "הָעָם", "עוֹבְרִין", "זֶה", "אַחַר", "זֶה", "וְהַמְמוּנֶה", "מְמַצְּעוֹ", "בֵּינוֹ", "לְבֵין", "הָעָם.", "כְּמִשְׁנָה", "הָרִאשׁוֹנָה.", "וְהָא", "דְתַנִּינָן.", "הַפְּנִימִין", "פְּטוּרִין", "וְהַחִיצוֹנִין", "חַיָיבִין.", "כְּמִשְׁנָה", "הָרִאשׁוֹנָה.", "אָמַר", "רִבִּי", "חֲנִינָה.", "בָּרִאשׁוֹנָה", "הָיוּ", "מִשְׁפָּחוֹת", "עוֹמְדוֹת", "וְהָאֲבֵילִין", "עוֹבְרִין.", "מִשֶׁרָבַת", "תַּחֲרות", "בְּצִיפֹּרִין", "הִתְקִין", "רִבִּי", "יוֹסֵי", "שֶׁיְּהוּ", "מִשְׁפָּחוֹת", "עוֹבְרוֹת", "וְהָאֲבֵילִים", "עוֹמְדִין.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "דְּסוֹפֶפְתָּה.", "חָזְרוּ", "הַדְּבָרִים", "לְיוֹשְׁנָן."]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4

def overturn (mourner bed : Bool) := mourner && bed
abbrev enough (start recite : Nat) := start + 60 ≤ recite ∨ recite + 60 ≤ start
def interrupts (alsoPrayer isPrayer : Bool) := !isPrayer || alsoPrayer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context2s2p6.drop 0).take 4 = ["תַּנֵּי", "רִבִּי", "יְהוּדָה", "אוֹמֵר."]) else
  false

theorem furniture (b : Bool) :
    ((words.drop 34).take 9 = ["כָּל", "הָעָם", "מְסוּבִּין", "עַל", "הָאָרֶץ", "וְהוּא", "מֵיסֵב", "עַל", "הַסַּפְסָל:"] ∧
     (words.drop 51).take 11 = ["סַפְסָל", "אֵין", "בּוֹ", "מִשּׁוּם", "כְּפִיַית", "הַמִּיטָּה.", "כֹּהֵן", "גָּדוֹל", "חַיָיב", "בִּכְפִיַית", "הַמִּיטָּה."]) ∧
    (overturn true false = overturn false false ∧ (overturn b false ≠ overturn b true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem hourOnEitherSide (d s : Nat) :
    ((words.drop 70).take 10 = ["אֶלָּא", "אִם", "כֵּן", "הִקְדִּימוּ", "שָׁעָה", "אַחַת", "אוֹ", "אִיחֲרוּ", "שָׁעָה", "אַחַת"] ∧
     (words.drop 88).take 10 = ["תִּיפְתָּר", "בְּאִינּוּן", "דַּהֲווֹן", "סָבְרִין", "דְּאִית", "בָּהּ", "עֹנָה", "וְלֵית", "בָּהּ", "עֹנָה."]) ∧
    ((¬enough d s ↔ d - s < 60 ∧ s - d < 60) ∧ enough (s+60) s ∧ ¬enough (s+59) s) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem twoInterruptions (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context2s2p6.drop 8).take 6 = ["מִשּׁוּם", "כָּבוֹד", "חַיָיבִין.", "מִשּׁוּם", "אֵבֶל", "פְּטוּרִין."] ∧
     (words.drop 103).take 5 = ["מַפְסִיקִין", "לְקִרְיַת", "שְׁמַע", "וְלֹא", "לִתְפִילָּה."] ∧
     (words.drop 110).take 5 = ["וְהִפְסִיקוּ", "רַבּוֹתֵינוּ", "לְקִרְיַת", "שְׁמַע", "וְלִתְפִילָּה."] ∧
     (words.drop 120).take 7 = ["מַתְנִיתָא", "בְיוֹם", "רִאשׁוֹן.", "מַה", "דְתַנֵּי", "בְּיוֹם", "שֵׁינִי."]) ∧
    (interrupts false p ≠ interrupts true p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BenchProcessionAndPrayer
