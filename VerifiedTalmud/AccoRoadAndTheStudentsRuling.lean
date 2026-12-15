import VerifiedTalmud.Catalog
/-! 6:1:6. The flags mark that the land lies to the right (east) of the road and that it is known to be exempt. The right side is pure and obligated unless known to be exempt; the left side is treated as Gentile land. Rebbi Ismael ben Rebbi Yose extends the line to Lablab in his father’s name. The flags mark that the ruling is given by a student and that it agrees with practice. After the incident with Rebbi at Acco, Rebbi Jacob bar Idi reports the decree that a student may not rule; a student’s ruling is no ruling even when correct. That a qualified teacher’s correct ruling binds is assumed. -/
namespace Talmud.AccoRoadAndTheStudentsRuling
open Catalog

def words : List String := ["הַמְּהַלֵּךְ", "מֵעַכּוֹ", "לְאַכְזִיב", "מִימִינוֹ", "לְמִזְרַח", "הַדֶּרֶךְ", "טְהוֹרָה", "מִשּׁוּם", "אֶרֶץ", "הָעַמִּים", "וְחַיֶיבֶת", "בְּמַעְשְׂרוֹת", "וּבַשְּׁבִיעִית", "עַד", "שֶׁתִּיוָודַע", "לָךְ", "שֶׁהִיא", "פְּטוּרָה.", "מִשְּׂמֹאלוֹ", "לְמַעֲרָב", "הַדֶּרֶךְ", "טְמֵיאָה", "מִשּׁוּם", "אֶרֶץ", "הָעַמִּים", "וּפְטוּרָה", "מִן", "הַמַּעְשְׂרוֹת", "וּמִן", "הַשְּׁבִיעִית", "עַד", "שֶׁתִּיוָודַע", "לָךְ", "שֶׁהִיא", "חַיֶיבֶת", "עַד", "שֶׁהוּא", "מַגִּיעַ", "לְאַכְזִיב.", "רִבִּי", "יִשְׁמָעֵאל", "בֵּי", "רִבִּי", "יוֹסֵי", "אָמַר", "מִשּׁוּם", "אָבִיו", "עַד", "לַבְּלַב.", "עַכּוֹ", "עַצְמָהּ", "מַה", "הִיא.", "רִבִּי", "אָחָא", "בַּר", "יַעֲקֹב", "בְּשֵׁם", "רִבִּי", "אִימִּי.", "מִן", "תְּרֵין", "עוֹבְדוֹי", "דְרִבִּי", "אֲנָן", "יָלְפִין", "עַכּוֹ", "יֵשׁ", "בָּהּ", "אֶרֶץ", "יִשְׂרָאֵל", "וְיֵשׁ", "בָּהּ", "חוּצָה", "לָאָרֶץ.", "רִבִּי", "הֲוָה", "בְעַכּוֹ", "חָמְתוּן", "אָכְלוּן", "פִּיתָּא", "נְקִיָיה", "אָמַר", "לוֹן", "מַה", "אַתּוּן", "לָתִין.", "אָמְרוּ", "לֵיהּ", "תַּלְמִיד", "אֶחָד", "בָּא", "לְכָאן", "וְהוֹרָה", "לָנוּ", "עַל", "מֵי", "בֵּיצִים", "שֶׁאֵין", "מַכְשִׁירִין.", "סָבְרִין", "מֵימַר", "וַאֲנָן", "שָׁלְקִין", "בֵּיעִין", "וְלָתִין", "בְּמֵיהֶן", "סָבְרִין", "מֵימַר", "מֵי", "שְׁלָק", "שֶׁל", "בֵּיצִים", "וְלֹא", "אָמַר", "אֶלָּא", "מֵי", "בֵּיצִים", "עַצְמָן.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "מֵאוֹתָהּ", "שָׁעָה", "גָזְרוּ", "שֶׁלֹּא", "יְהֵא", "תַלְמִיד", "מוֹרֶה", "הוֹרַיָיה.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "הוּנָא", "תַּלְמִיד", "שֶׁהוֹרָה", "אֲפִילוּ", "כַהֲלָכָה", "אָין", "הוֹרָאָתוֹ", "הוֹרַיָיה."]

abbrev roadObligated (rightSide knownExempt : Bool) : Bool := rightSide && !knownExempt
abbrev rulingBinds (byStudent accordingToPractice : Bool) : Bool := !byStudent && accordingToPractice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 40).take 4 = ["יִשְׁמָעֵאל", "בֵּי", "רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 59).take 1 = ["אִימִּי."]) else
  if p = «rabi» then decide ((words.drop 75).take 3 = ["רִבִּי", "הֲוָה", "בְעַכּוֹ"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 121).take 3 = ["יַעֲקֹב", "בַּר", "אִידִי"]) else
  false

theorem textualCase (r k : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     (words.drop 3).take 9 = ["מִימִינוֹ", "לְמִזְרַח", "הַדֶּרֶךְ", "טְהוֹרָה", "מִשּׁוּם", "אֶרֶץ", "הָעַמִּים", "וְחַיֶיבֶת", "בְּמַעְשְׂרוֹת"]) ∧
    (roadObligated r k = true ↔ r = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases k <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     (words.drop 137).take 6 = ["תַּלְמִיד", "שֶׁהוֹרָה", "אֲפִילוּ", "כַהֲלָכָה", "אָין", "הוֹרָאָתוֹ"]) ∧
    (rulingBinds s p = true ↔ s = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.AccoRoadAndTheStudentsRuling
