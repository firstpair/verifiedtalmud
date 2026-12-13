import VerifiedTalmud.Catalog
/-! 6:8:9. In the reimbursement arrangement, Rabbi Zeira relies on the shopkeeper as agent while Rabbi Hila relies on the worker. The two routes yield different results exactly when reimbursement is promised and the shopkeeper cannot act as agent in the stated case. Changing the cash advance into an undertaking to reimburse raises concern under both explanations exactly where the shopkeeper can serve as agent. -/
namespace Talmud.ZeiraAndHilaOnTheShopkeeper
open Catalog

def words : List String := ["תַּנִּי", "אוֹמֵר", "הוּא", "אָדָם", "לְפוֹעֵל", "הֵילָךְ", "דֵּינַר", "זֶה", "אֲכוֹל", "בּוֹ.", "הֵילָךְ", "דֵּינַר", "זֶה", "שְׁתֵה", "בּוֹ", "וְאֵינוֹ", "חוֹשֵׁשׁ", "עַל", "שְׂכָרוֹ", "לֹא", "מִשּׁוּם", "שְׁבִיעִית", "וְלֹא", "מִשּׁוּם", "מַעְשְׂרוֹת", "וְלֹא", "מִשּׁוּם", "יַיִן", "נֶסֶךְ.", "אֲבָל", "אִם", "אָמַר", "לוֹ", "צֵא", "וּלְקַח", "לָךְ", "כִּכָּר", "וַאֲנִי", "נוֹתֵן", "לָךְ", "דָּמִים.", "צֵא", "וּלְקַח", "לָךְ", "רְבִיעִית", "שֶׁל", "יַיִן", "וַאֲנִי", "נוֹתֵן", "לָךְ", "דָּמִים", "חוֹשְׁשִׁין", "עַל", "שְׂכָרוֹ", "מִשּׁוּם", "שְׁבִיעִית", "וּמִשּׁוּם", "מַעְשְׂרוֹת", "וּמִשּׁוּם", "יַיִן", "נֶסֶךְ.", "אָמַר", "רִבִּי", "זְעִירָא", "נַעֲשֶׂה", "הַחֶנְוָונִי", "שְׁלוּחוֹ", "שֶׁל", "בַּעַל", "הַבַּיִת", "לְזַכּוֹת", "לַפּוֹעֵל.", "אָמַר", "רִבִּי", "הִילָא", "פּוֹעֵל", "זִכֶּה", "לְבַעַל", "הַבַּיִת", "מִשֶּׁל", "חֶנְוָונִי", "וְחוֹזֵר", "וְזוֹכֶה", "לְעַצְמוֹ.", "מַה", "נְפַק", "מִבֵּינֵיהוֹן.", "הָיָה", "הַחֶנְוָונִי", "חֵרֵשׁ", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "זְעִירָא", "לֹא", "חָשַׁשׁ", "שֶׁאֵין", "שְׁלִיחוּת", "לְחֵרֵשׁ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "הִילָא", "חוֹשֵׁשׁ."]

def concern (viaWorker reimbursement shopCanAct : Bool) := reimbursement && (viaWorker || shopCanAct)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 62).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 73).take 2 = ["רִבִּי", "הִילָא"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 64).take 6 = ["נַעֲשֶׂה", "הַחֶנְוָונִי", "שְׁלוּחוֹ", "שֶׁל", "בַּעַל", "הַבַּיִת"] ∧
     (words.drop 75).take 6 = ["פּוֹעֵל", "זִכֶּה", "לְבַעַל", "הַבַּיִת", "מִשֶּׁל", "חֶנְוָונִי"] ∧
     (words.drop 96).take 3 = ["שֶׁאֵין", "שְׁלִיחוּת", "לְחֵרֵשׁ."]) ∧
    (concern true r a ≠ concern false r a ↔ r = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 5).take 5 = ["הֵילָךְ", "דֵּינַר", "זֶה", "אֲכוֹל", "בּוֹ."] ∧
     (words.drop 33).take 8 = ["צֵא", "וּלְקַח", "לָךְ", "כִּכָּר", "וַאֲנִי", "נוֹתֵן", "לָךְ", "דָּמִים."] ∧
     (words.drop 99).take 5 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "הִילָא", "חוֹשֵׁשׁ."]) ∧
    ((concern true false a ≠ concern true true a ∧ concern false false a ≠ concern false true a) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ZeiraAndHilaOnTheShopkeeper
