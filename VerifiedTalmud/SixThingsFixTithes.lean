import VerifiedTalmud.Catalog
/-! 4:1:1–2. A true flag means the oil was collected in the hand; a false flag that it was squeezed directly onto the body. The list has four items in its first clause and then two more. -/
namespace Talmud.SixThingsFixTithes
open Catalog

def paragraph1 : List String := ["משנה:", "הַכּוֹבֵשׁ", "הַשּׁוֹלֵק", "הַמּוֹלֵחַ", "בַּשָּׂדֶה", "חַיָיב.", "הַמְכַמֵּר", "בָּאֲדָמָה", "פָּטוּר.", "הַמְטַבֵּל", "בַּשָּׂדֶה", "פָּטוּר.", "הַפּוֹצֵעַ", "זֵיתִים", "שֶׁיֵּצֵא", "מֵהֶן", "הַשְּׂרָף", "פָּטוּר.", "הַטּוֹחֵט", "זֵיתִים", "עַל", "בְּשָׂרוֹ", "פָטוּר", "וְאִם", "סָחַט", "וְנָתַן", "לְתוֹךְ", "יָדוֹ", "חַיָיב.", "הַמְקַפֶּה", "לְתַבְשִׁיל", "פָּטוּר", "וְלִקְדֵירָה", "חַיָיב", "מִפְּנֵי", "שֶׁהוּא", "כְבוֹר", "קָטָן."]
def paragraph2 : List String := ["הלכה:", "אוֹר", "טוֹבֵל", "מִקַּח", "טוֹבֵל", "מֶלַח", "טוֹבֶלֶת", "תְּרוּמָה", "טוֹבֶלֶת.", "שַׁבָּת", "טוֹבֶלֶת.", "חֲצַר", "בֵּית", "שְׁמִירָה", "טוֹבֶלֶת.", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "מִקַּח", "בְּשַׁבָּת", "אֵינָהּ", "תּוֹרָה.", "רִבִּי", "אִמִּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הַמְחוּוָר", "שֶׁבְּכוּלָּן", "זוֹ", "חֲצַר", "בֵּית", "שְׁמִירָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev liable (intoHand : Bool) := intoHand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 55).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-ammi» then decide ((words.drop 61).take 1 = ["אִמִּי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 64).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 6 = ["וְאִם", "סָחַט", "וְנָתַן", "לְתוֹךְ", "יָדוֹ", "חַיָיב."]) ∧
    (liable h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 39).take 8 = ["אוֹר", "טוֹבֵל", "מִקַּח", "טוֹבֵל", "מֶלַח", "טוֹבֶלֶת", "תְּרוּמָה", "טוֹבֶלֶת."] ∧
     (words.drop 47).take 2 = ["שַׁבָּת", "טוֹבֶלֶת."] ∧
     (words.drop 49).take 4 = ["חֲצַר", "בֵּית", "שְׁמִירָה", "טוֹבֶלֶת."]) ∧
    (a = 4 → b = 2 → a + b = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SixThingsFixTithes
