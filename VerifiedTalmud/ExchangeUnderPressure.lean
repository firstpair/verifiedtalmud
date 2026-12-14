import VerifiedTalmud.Catalog
/-! 2:3:6–7. He should not mean to make the coin wholly profane, and he exchanges it again for silver. Version 1 is Rabbi Ḥaggai’s report, which allows the exchange under pressure. Versions 2 and 3 uphold it only after the fact. -/
namespace Talmud.ExchangeUnderPressure
open Catalog

def paragraph6 : List String := ["מִכָּל", "מָקוֹם", "לֹא", "יָצָאת", "לְחוּלִין.", "אָמַר", "רִבִּי", "יוֹנָה", "לֹא", "יִתְכַּוֵּין", "לַעֲשׂוֹתָהּ", "חוּלִין", "בְּרוּרִין.", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן", "דְּתַנִּינָן", "לֹא", "שֶׁיְּקַיֵים", "כֵּן", "אֶלָּא", "חוֹזֵר", "וּמְחַלְלוֹ", "עַל", "הַכֶּסֶף."]
def paragraph7 : List String := ["רִבִּי", "חַגַּי", "אָמַר", "קוֹמֵי", "רִבִּי", "זְעִירָא", "מְנַחֵם", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "כָּל", "שֶׁאָמְרוּ", "בִדְמַאי", "מְחַלְּלִין", "בְּוַדַּאי", "מְחַלְּלִין", "אוֹתוֹ", "מִדּוֹחַק.", "וְהָתַנִּינָן", "מְחַלְּלִין", "כֶּסֶף", "עַל", "נְחוֹשֶׁת", "מִדּוֹחַק.", "הָא", "כֶסֶף", "עַל", "כֶּסֶף", "לֹא.", "רִבִּי", "בָּא", "בַּר", "כֹּהֵן", "אָמַר", "קוֹמֵי", "רִבִּי", "יוֹנָה", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כָּל", "שֶׁאָמְרוּ", "בִדְמַאי", "מְחַלְּלִין", "בְּוַדַּאי", "עָבַר", "וְחִילְּלוֹ", "מְחוּלָּל.", "רִבִּי", "יוּדָן", "בֶּן", "פָּזִי", "רִבִּי", "שִׁמְעוֹן", "בַּר", "בָּא", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "כָּל", "שֶׁאָמְרוּ", "בִדְמַאי", "מְחַלְּלִין", "בְּוַדַּאי", "עָבַר", "וְחִילְּלָן", "מְחוּלָּלִין."]

def words : List String := paragraph6 ++ paragraph7
abbrev properIntent (meansFullyProfane redeemsAgain : Bool) := !meansFullyProfane && redeemsAgain
abbrev exchanged (version : Nat) (pressed transgressed : Bool) := if version = 1 then pressed || transgressed else transgressed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 5).take 3 = ["אָמַר", "רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-haggai» then decide ((words.drop 26).take 2 = ["רִבִּי", "חַגַּי"]) else
  if p = «rav-zera» then decide ((words.drop 30).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-abba-b-cohen» then decide ((words.drop 55).take 4 = ["רִבִּי", "בָּא", "בַּר", "כֹּהֵן"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 76).take 4 = ["רִבִּי", "יוּדָן", "בֶּן", "פָּזִי"]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 80).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "בָּא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 8).take 4 = ["לֹא", "יִתְכַּוֵּין", "לַעֲשׂוֹתָהּ", "חוּלִין"]) ∧
    (properIntent i true = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 40).take 3 = ["בְּוַדַּאי", "מְחַלְּלִין", "אוֹתוֹ"]) ∧
    (exchanged 1 true false = true ∧ exchanged 2 true false = false ∧ exchanged 2 false true = true ∧ exchanged 3 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExchangeUnderPressure
