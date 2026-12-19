import VerifiedTalmud.Catalog
/-! 4:4:1. For an intermediary not trusted about tithes, require an identifiable seller and no reported substitution. Claiming that a replacement is trustworthy does not restore credibility. The continuation also requires the purchaser’s instruction that he will pay. Compare the two tests holding the reported seller fixed. -/
namespace Talmud.ACommissionToBuyTithedGoods
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "לְמִי", "שֶׁאֵינוֹ", "נֶאֱמָן", "עַל", "הַמַּעְשְׂרוֹת", "קַח", "לִי", "מִמִּי", "שֶׁהוּא", "נֶאֱמָן", "וּמִי", "שֶׁהוּא", "מְעַשֵּׂר", "אֵינוֹ", "נֶאֱמָן.", "מֵאִישׁ", "פְּלוֹנִי", "הֲרֵי", "זֶה", "נֶאֱמָן.", "הָלַךְ", "לִיקַח", "מִמֶּנּוּ", "אָמַר", "לוֹ", "לֹא", "מְצָאתִיו", "וְלָקַחְתִּי", "לְךָ", "מֵאֶחָד", "שֶׁהוּא", "נֶאֱמָן", "אֵינוֹ", "נֶאֱמָן."]

def context4s4p2 : List String := ["הלכה:", "תַּנִּי", "אָמַר", "רִבִּי", "יוֹסֵי", "אֲפִילוּ", "אָמַר", "לוֹ", "מִפְּלוֹנִי", "אֵינוֹ", "נֶאֱמָן", "עַד", "שֶׁיֹּאמַר", "לוֹ", "קַח", "וַאֲנִי", "נוֹתֵן", "מָעוֹת.", "מַה", "טַעֲמָא", "דְּרִבִּי", "יוֹסֵי", "אֲנִי", "אוֹמֵר", "אֶחָד", "קָרוֹב", "מָצָא", "וְלָקַח", "מִמֶּנּוּ", "דְּתַנֵּינָן", "תַּמָּן", "הִתְקַבֵּל", "לִי", "גִיטִּי", "בְּמָקוֹם", "פְּלוֹנִי", "אוֹכֶלֶת", "בִּתְרוּמוֹת", "עַד", "שֶׁיַּגִּיעַ", "גֶּט", "לְאוֹתוֹ", "מָקוֹם", "רִבִּי", "לָעְזָר", "אוֹסֵר", "מִיַּד.", "מַה", "טַעֲמָא", "דְּרִבִּי", "לָעְזָר", "אֲנִי", "אוֹמֵר", "אַחַר", "הַדֶּלֶת", "מְצָאוֹ.", "אָתָא", "דְּרִבִּי", "אֶלְעָזָר", "כְּרִבִּי", "יוֹסֵי", "וּדְּרִבִּי", "יוֹסֵי", "כְּרִבִּי", "לָעְזָר.", "דְּרִבִּי", "יוֹסֵי", "רִיבָּה", "מִן", "דְּרִבִּי", "לָעְזָר", "וְלֹא", "מוֹדֶה", "רִבִּי", "לָעְזָר", "שֶׁאִם", "אָמַר", "לוֹ", "אַל", "תְּקַבְּלֵהוּ", "לִי", "אֶלָּא", "בְמָקוֹם", "פְּלוֹנִי", "שֶׁהִיא", "אוֹכֶלֶת", "בִּתְרוּמָה", "עַד", "שֶׁיַּגִּיעַ", "גֶּט", "לְאוֹתוֹ", "מָקוֹם.", "וְהָכָא", "אֲפִילוּ", "אָמַר", "לוֹ", "מִפְּלוֹנִי", "אֵינוֹ", "נֶאֱמָן", "עַד", "שֶׁיֹּאמַר", "לוֹ", "קַח", "וַאֲנִי", "נוֹתֵן", "לוֹ", "מָעוֹת.", "מַה", "טַעֲמָא", "דְּרִבִּי", "יוֹסֵי", "אֲנִי", "אוֹמֵר", "אֶחָד", "קָרוֹב", "מָצָא", "וְלָקַח", "מִמֶּנּוּ."]
def trusted (named switched : Bool) := named && !switched
def stricter (named switched directPay : Bool) := trusted named switched && directPay
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context4s4p2.drop 3).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (n s : Bool) :
    ((words.drop 7).take 5 = ["קַח", "לִי", "מִמִּי", "שֶׁהוּא", "נֶאֱמָן"] ∧
     (words.drop 17).take 5 = ["מֵאִישׁ", "פְּלוֹנִי", "הֲרֵי", "זֶה", "נֶאֱמָן."] ∧
     (words.drop 27).take 9 = ["לֹא", "מְצָאתִיו", "וְלָקַחְתִּי", "לְךָ", "מֵאֶחָד", "שֶׁהוּא", "נֶאֱמָן", "אֵינוֹ", "נֶאֱמָן."]) ∧
    (trusted n s = true ↔ n = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

theorem consequence (n s d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 5 = ["מֵאִישׁ", "פְּלוֹנִי", "הֲרֵי", "זֶה", "נֶאֱמָן."]) ∧
    (((context4s4p2.drop 11).take 7 = ["עַד", "שֶׁיֹּאמַר", "לוֹ", "קַח", "וַאֲנִי", "נוֹתֵן", "מָעוֹת."]) ∧ (trusted n s ≠ stricter n s d ↔ n = true ∧ s = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> cases d <;> decide

end Talmud.ACommissionToBuyTithedGoods
