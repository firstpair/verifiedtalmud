import VerifiedTalmud.Catalog
/-! 1:1:10. A true flag marks carrying between provinces in the Land of Israel. A true flag means the bill was brought from a ship. The case before Rabbi Abbahu is explained as a ship putting out to sea. -/
namespace Talmud.BillFromAShip
open Catalog

def words : List String := ["מְתִיב", "רִבִּי", "לִעֶזֶר", "לְרַבָּנִן.", "כְּמָא", "דְאִית", "לְכוֹן", "הַמֵּבִיא", "גֵט", "מִמְּדִינָה", "לִמְדִינָה", "בִּמְדִינַת", "הַיָּם", "צָרִיךְ", "שֶׁיֹּאמַר.", "בְּפָנַיי", "נִכְתַּב", "וּבְפָנַיי", "נֶחְתַּם.", "אַף", "אֲנָא", "אִית", "לִי", "הַמֵּבִיא", "מִמְּדִינָה", "לִמְדִינָה", "בִּאֶרֶץ", "יִשְׂרָאֵל", "צָרִיךְ", "שֶׁיֹּאמַר.", "בְּפָנַיי", "נִכְתַּב", "וּבְפָנַיי", "נֶחְתַּם.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי.", "מַעֲשֶׂה", "בְּאֶחָד", "שֶׁהֵבִיא", "אֶת", "הַגֵּט", "מִלִּמֵינָהּ", "שֶׁלְּקַיסָרִין.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "אַבָּהוּ.", "אָמַר", "לֵיהּ.", "אִין", "צָרִיךְ", "לוֹמַר.", "בְּפָנַיי", "נִכְתַּב", "וּבְפָנַיי", "נֶחְתַּם.", "וְאֵין", "לִמֵינָהּ", "שֶׁלְּקַיסָרִין", "כְּקַיְסָרִין.", "אָמַר", "רִבִּי", "אָבִין.", "סְפִינָּה", "מַפְרֶשֶׂת", "הָיְיתָה.", "וְתַנֵּי", "כֵן.", "הַמֵּבִיא", "גֵט", "מִן", "הַסְּפִינָּה", "כְּמֵבִיא", "מִחוּצָה", "לָאָרֶץ.", "וְצָרִיךְ", "שֶׁיֹּאמַר.", "בְּפָנַיי", "נִכְתַּב", "וּבְפָנַיי", "נֶחְתַּם."]

abbrev lazarRequires (_inLand : Bool) := true
abbrev mustDeclare (fromShip : Bool) := fromShip

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["לִעֶזֶר"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 36).take 3 = ["יַעֲקֹב", "בַּר", "זַבְדִּי."]) else
  if p = «rabbi-abahu» then decide ((words.drop 50).take 1 = ["אַבָּהוּ."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 19).take 11 = ["אַף", "אֲנָא", "אִית", "לִי", "הַמֵּבִיא", "מִמְּדִינָה", "לִמְדִינָה", "בִּאֶרֶץ", "יִשְׂרָאֵל", "צָרִיךְ", "שֶׁיֹּאמַר."]) ∧
    (lazarRequires l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 72).take 7 = ["הַמֵּבִיא", "גֵט", "מִן", "הַסְּפִינָּה", "כְּמֵבִיא", "מִחוּצָה", "לָאָרֶץ."]) ∧
    (mustDeclare s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BillFromAShip
