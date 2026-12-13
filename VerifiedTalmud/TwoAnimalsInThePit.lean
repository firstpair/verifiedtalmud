import VerifiedTalmud.Catalog
/-! 3:4:3. Rabbi Eliezer leaves the second animal in the pit with provision for its care. Rabbi Yehoshua allows the second to be raised as well. The first animal is raised in both procedures. Of the pair, one remains below by the first procedure and none by the second. -/
namespace Talmud.TwoAnimalsInThePit
open Catalog

def words : List String := ["אוֹתוֹ", "וְאֶת", "בְּנוֹ", "שֶׁנָּפְלוּ", "לַבּוֹר.", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר.", "יַעֲלֶה", "אֶת", "הָרִאשׁוֹן", "עַל", "מְנָת", "לִשְׁחוֹט.", "וְיִשְׁחוֹט.", "וְהַשֵּׁינִי", "עוֹשִׂין", "לוֹ", "פַרְנָסָה", "בִמְקוֹמוֹ", "שֶׁלֹּא", "יָמוּת.", "רִבִּי", "יְהוֹשֻׁע", "אוֹמֵר.", "יַעֲלֶה", "אֶת", "הָרִאשׁוֹן", "עַל", "מְנָת", "לִשְׁחוֹט.", "וְלֹא", "יִשְׁחוֹט.", "וְיַעֲרִים", "וְיַעֲלֶה", "אֶת", "הַשֵּׁינִי.", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "חִישֵּׁב", "לִשְׁחוֹט", "אֶחָד", "מֵהֶן", "מוּתָּר.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָעֵי.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "לִיעֶזֶר.", "תַּמָּן", "הוּא", "אָמַר.", "מוּתָּר", "לְהַעֲרִים.", "וְהָכָא", "הוּא", "אָמַר.", "אָסוּר", "לְהַעֲרִים.", "תַּמָּן", "מִשּׁוּם", "בַּל", "יֵירָאֶה", "וּבַל", "יִמָּצֵא.", "וְהָכָא", "מָה", "אִית", "לָךְ.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוֹשׁוּעַ.", "תַּמָּן", "הוּא", "אָמַר.", "אָסוּר", "לְהַעֲרִים.", "וְהָכָא", "הוּא", "אָמַר.", "מוּתָּר", "לְהַעֲרִים.", "אָמַר", "רִבִּי", "אִידִי.", "כָּאן", "שְׁבוּת.", "וְכָאן", "חַיָיב", "חַטָּאת.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "הָכָא", "כְּדֵי", "לָחוּס", "עַל", "נִיכְסֶיהֶן", "שֶׁל", "יִשְׂרָאֵל.", "תַּמָּן", "מָה", "אִית", "לָךְ.", "רִבִּי", "יִצְחָק", "וְרִבִּי", "יֹאשִׁיָה.", "חַד", "כְּהָדֵין", "וְחַד", "כְהָדֵין."]

def raised (p : Person) : Nat := if p = «rabbi-eliezer-b-hyrcanus» then 1 else if p = «rabbi-yehoshua-b-hananyah» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 22).take 2 = ["רִבִּי", "יְהוֹשֻׁע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 15).take 7 = ["וְהַשֵּׁינִי", "עוֹשִׂין", "לוֹ", "פַרְנָסָה", "בִמְקוֹמוֹ", "שֶׁלֹּא", "יָמוּת."] ∧
     (words.drop 33).take 4 = ["וְיַעֲרִים", "וְיַעֲלֶה", "אֶת", "הַשֵּׁינִי."]) ∧
    (raised «rabbi-yehoshua-b-hananyah» = raised «rabbi-eliezer-b-hyrcanus» + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 7 = ["יַעֲלֶה", "אֶת", "הָרִאשׁוֹן", "עַל", "מְנָת", "לִשְׁחוֹט.", "וְיִשְׁחוֹט."] ∧
     (words.drop 31).take 2 = ["וְלֹא", "יִשְׁחוֹט."]) ∧
    (2 - raised «rabbi-eliezer-b-hyrcanus» = 1 ∧ 2 - raised «rabbi-yehoshua-b-hananyah» = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAnimalsInThePit
