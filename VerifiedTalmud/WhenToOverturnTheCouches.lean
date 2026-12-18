import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:5:22. The first flag selects Rebbi Eliezer’s view; at the moment the dead has left the courtyard gate but the grave is not yet closed, only he requires overturning. They had already overturned them at Rebbi Eliezer’s word when the bier left the gate; once the grave is closed both views agree. -/
namespace Talmud.WhenToOverturnTheCouches
open Catalog

def words : List String := ["מֵאֵימָתַי", "כוֹפִין", "אֶת", "הַמִּיטּוֹת.", "מִשֶּׁיָּצָא", "הַמֵּת", "מִפֶּתַח", "הֶחָצֵר.", "דִּבְרֵי", "רִבִּי", "לִיעֶזֶר.", "וְרִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "מִשֶׂיִּסָּתֵם", "הַגּוֹלָל.", "וּכְשֶׁמֵּת", "רַבָּן", "גַּמְלִיאֵל", "כֵּיוָן", "שֶׁיָּצָא", "מִפֶּתַח", "הֶחָצֵר", "אָמַר", "רִבִּי", "לִיעֶזֶר", "לַתַּלְמִידִים.", "כְּפוּ", "אֶת", "הַמִּיטּוֹת.", "וּכְשֶׁנּסְתָּם", "הַגּוֹלָל", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "לַתַּלְמִידִים.", "כְּפוּ", "אֶת", "הַמִּיטּוֹת.", "אָמְרוּ", "לוֹ.", "כְּבָר", "כָּפִינוּם", "עַל", "פִּי", "זָקֵן.", "בְּעֶרֶב", "שַׁבָּת", "הוּא", "זוֹקֵף", "אֶת", "מִיטּוֹתָיו.", "בְּמּוֹצָאֵי", "שַׁבָּת", "הוּא", "כוֹפָן.", "תַּנֵּי.", "דַּרְגֵּשׁ", "נִזְקֶפֶת", "וְאֵינָהּ", "נִכְפֵּית.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "שׁוֹמֵט", "אַת", "קְלַמֶנְטָרִין", "שֶׁלָּהּ", "וְדַייוֹ.", "רִבִּי", "יוֹסֵה", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "מִיטָּה", "שֶׁנַּקְלִיטֶיהָ", "עוֹלִין", "וְיוֹרְדִין", "עִמָּהּ", "שׁוֹמְטָן", "וְדַייוֹ."]

abbrev overturnNow (byEliezer leftGate graveClosed : Bool) := if byEliezer then leftGate else graveClosed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 25).take 1 = ["לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 12).take 1 = ["יְהוֹשֻׁעַ"]) else
  if p = «rabban-gamliel» then decide ((words.drop 17).take 2 = ["רַבָּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 62).take 3 = ["שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 71).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 74).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 83).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-assi» then decide ((words.drop 88).take 2 = ["רִבִּי", "יָסָא."]) else
  false

theorem textualCase  :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-assi» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 4).take 3 = ["מִשֶּׁיָּצָא", "הַמֵּת", "מִפֶּתַח"]) ∧
    (overturnNow true true false = true ∧ overturnNow false true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-assi» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 41).take 4 = ["כְּבָר", "כָּפִינוּם", "עַל", "פִּי"]) ∧
    (overturnNow true true true = true ∧ overturnNow false true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenToOverturnTheCouches
