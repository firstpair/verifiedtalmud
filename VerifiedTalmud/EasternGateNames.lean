import VerifiedTalmud.Catalog
/-! 5:1:15. Omit the initial mention of the eastern gate. The next seven labels form a list without repetition. Compare both ordered lists. Count the preliminary mention separately and check that the other six labels agree. -/
namespace Talmud.EasternGateNames
open Catalog

def words : List String := ["נִיחָא", "בְשִׁילוֹ", "וּבְבֵית", "עוֹלָמִים.", "דָּמַר", "רִבִּי", "אָחָא", "בְשֵׁם", "שְׁמוּאֵל", "בַּר", "רַב", "יצְחָק.", "כַּמָּה", "יָגְעוּ", "נְבִיאִים", "הָרִאשׁוֹנִים", "לַעֲשׂוֹת", "שַׁעַר", "הַמִּזְרָחִי", "שֶׁתְּהֵא", "הַחַמָּה", "מְצַמְצֶמֶת", "בּוֹ", "בְּאֶחָד", "בִּתְקוּפַת", "טֵבֵת", "וּבְאֶחָד", "בִּתְקוּפַת", "תַּמּוּז.", "שִׁבְעָה", "שֵׁמוֹת", "נִקְרְאוּ", "לוֹ.", "שַׁעַר", "סוּר.", "שַׁעַר", "הַיְּסוֹד.", "שַׁעַר", "חֲרְיסִית.", "שַׁעַר", "אֵיתוֹן.", "שַׁעַר", "הַתָּוֶוךְ.", "שַׁעַר", "חָדָשׁ.", "שַׁעַר", "הָעֶלְיוֹן.", "שַׁעַר", "סוּר.", "שֶׁשָּׁם", "הָיוּ", "טְמֵאִים", "פּוֹרְשִׁין.", "הָדָא", "הוּא", "דִכְתִיב", "סוּרוּ", "טָמֵא", "קָרְאוּ", "לָמוֹ.", "שַׁעַר", "הַיְּסוֹד.", "שֶׁשָּׁם", "הָיוּ", "מִיַיסְּדִין", "אֶת", "הַהֲלָכָה.", "שַׁעַר", "חֲרְיסִית.", "שֶׁהוּא", "מְכוּוָּן", "כְּנֶגֶד", "זְרִיחַת", "הַחַמָּה.", "הֵיךְ", "מַה", "דְאַתְּ", "אָמַר", "הָאוֹמֵר", "לַחֶרֶס", "וְלֹא", "יִזְרָח.", "שַׁעַר", "הָאֵיתוֹן.", "שֶׁהוּא", "מְשַׁמֵּשׁ", "כְּנִיסָה", "וִיצִיאָה.", "שַׁעַר", "הַתָּוֶוךְ.", "שֶׁהוּא", "מְיוּסַד", "בֵּין", "שְׁנֵי", "שְׁעָרִים.", "שַׁעַר", "חָדָשׁ.", "שֶׁשָּׁם", "חִידְּשׁוּ", "סוֹפְרִים", "אֶת", "הַהֲלָכָה.", "שַׁעַר", "הָעֶלְיוֹן.", "שֶׁהוּא", "לְמַעֲלָה", "מֵעֶזְרַת", "יִשְׂרָאֵל", "הַחַיִל", "וְעֶזְרַת", "הַנָּשִׁים.", "וּמַעֲלָה", "יְתֵירָה", "הָיְתָה", "בְבֵית", "הָעוֹלָמִים."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 17).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula

def namesHere := hits.map (fun i => letters (words.getD (i+1) ""))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 8).take 1 = ["שְׁמוּאֵל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 29).take 4 = ["שִׁבְעָה", "שֵׁמוֹת", "נִקְרְאוּ", "לוֹ."] ∧
     (words.drop 33).take 6 = ["שַׁעַר", "סוּר.", "שַׁעַר", "הַיְּסוֹד.", "שַׁעַר", "חֲרְיסִית."]) ∧
    (((namesHere.drop 1).take 7).eraseDups.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 39).take 2 = ["שַׁעַר", "אֵיתוֹן."] ∧
     (words.drop 82).take 2 = ["שַׁעַר", "הָאֵיתוֹן."]) ∧
    (namesHere.length = 15 ∧ ((namesHere.drop 1).take 7).set 3 (letters "האיתון") = namesHere.drop 8 ∧ namesHere.getD 4 [] = letters "איתון") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EasternGateNames
