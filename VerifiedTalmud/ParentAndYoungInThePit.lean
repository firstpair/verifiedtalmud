import VerifiedTalmud.Catalog
/-! 3:3:10. Rabbi Eliezer supplies food to the second animal below. Rabbi Yehoshua’s procedure brings it up too, an increase of one in the number lifted. Starting with the parent and its young, an empty pit after the prescribed lifts distinguishes Rabbi Yehoshua’s procedure. -/
namespace Talmud.ParentAndYoungInThePit
open Catalog

def words : List String := ["אֹתוֹ", "וְאֶת", "בְּנוֹ", "שֶׁנָּפְלוּ", "לַבּוֹר.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר.", "יַעֲלֶה", "אֶת", "הָרִאשׁוֹן", "עַל", "מְנָת", "לִשְׁחוֹט", "וְיִשְׁחוֹט.", "וְהַשֵּׁינִי", "עוֹשִׂין", "לֹו", "פַרְנָסָה", "שֶׁלֹּא", "יָמוּת.", "רִבִּי", "יוֹשׁוּעַ", "אוֹמֵר.", "יַעֲלֶה", "אֶת", "הָרִאשׁוֹן", "עַל", "מְנָת", "לִשְׁחוֹט", "וְלֹא", "יִשְׁחוֹט", "וְיַעֲרִים", "וְיַעֲלֶה", "אֶת", "הַשֵּׁינִי.", "אַף", "עַל", "פִּי", "שֶׁחִישֵּׁב", "שֶׁלֹּא", "לִשְׁחוֹט", "אֶחָד", "מֵהֶן", "מוּתָּר.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָעֵי.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "אֱלִיעֶזֶר.", "תַּמָּן", "הוּא", "אָמַר.", "אָסוּר", "לְהַעֲרִים.", "וְהָכָא", "הוּא", "אָמַר.", "מוּתָּר", "לְהַעֲרִים.", "הָכָא", "מִשּׁוּם", "בַּל", "יֵירָאֶה", "וּבַל", "יִמָּצֵא.", "תַּמָּן", "מָה", "אִית", "לָךְ.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יְהוֹשֻׁעַ.", "תַּמָּן", "הוּא", "אָמַר.", "מוּתָּר", "לְהַעֲרִים.", "וְהָכָא", "הוּא", "אָמַר.", "אָסוּר", "לְהַעֲרִים.", "אָמַר", "רִבִּי", "אִידִי.", "כָּאן", "שְׁבוּת.", "וְכָאן", "חִיּוּב", "חַטָּאת.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "תַּמָּן", "כְּדֵי", "לָחוּס", "עַל", "נִכְסֶיהֶן", "שֶׁל", "יִשַׂראֵל.", "הָכָא", "מָה", "אִית", "לָךְ."]

def lifted (yehoshua : Bool) : Nat := if yehoshua then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 2 = ["רִבִּי", "אֱלִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 21).take 2 = ["רִבִּי", "יוֹשׁוּעַ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 7 = ["יַעֲלֶה", "אֶת", "הָרִאשׁוֹן", "עַל", "מְנָת", "לִשְׁחוֹט", "וְיִשְׁחוֹט."] ∧
     (words.drop 15).take 6 = ["וְהַשֵּׁינִי", "עוֹשִׂין", "לֹו", "פַרְנָסָה", "שֶׁלֹּא", "יָמוּת."] ∧
     (words.drop 32).take 4 = ["וְיַעֲרִים", "וְיַעֲלֶה", "אֶת", "הַשֵּׁינִי."]) ∧
    (lifted true = lifted false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 15).take 6 = ["וְהַשֵּׁינִי", "עוֹשִׂין", "לֹו", "פַרְנָסָה", "שֶׁלֹּא", "יָמוּת."] ∧
     (words.drop 32).take 4 = ["וְיַעֲרִים", "וְיַעֲלֶה", "אֶת", "הַשֵּׁינִי."]) ∧
    (2 - lifted y = 0 ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ParentAndYoungInThePit
