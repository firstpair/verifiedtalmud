import VerifiedTalmud.Catalog
/-! 7:4:5. In the precedent before the subsequent discussion of seclusion, split exactly two witnesses between morning and evening. Only the one-and-one split fails to produce two witnesses to the same encounter. With witnesses partitioned into these two encounters, any three observations by distinct witnesses force at least one pair at a single encounter. The calculation concerns grouping alone and leaves the other conditions open. -/
namespace Talmud.YirmeyaAndTheTwoWitnessTimes
open Catalog

def words : List String := ["שֶׁלֹּא", "עָמַד", "מְאוֹתוֹ", "הַחוֹלִי.", "וְעֶבֶד", "וְשִׁפְחָה", "נֶאֱמָנִין.", "יוֹדְעִין", "הֵן", "הָעֵדִים", "שֶׁבְּשָׁעָה", "שֶׁנִּתְיַיחֲדָה", "עִמּוֹ", "שֶׁהָיָה", "שָׁם", "עֶבֶד", "וְשִׁפְחָה.", "כְּהָדָא.", "נִתְיַיחֲדָה", "עִמּוֹ", "בִּפְנֵי", "שְׁנַיִם", "צְרִיכָה", "הִימֶּינּוּ", "גֵט", "שֵׁינִי.", "בְּאֶחָד", "אֵינָהּ", "צְרִיכָה", "מִמֶּנּוּ", "גֵט", "שֵׁינִי.", "בְּאֶחָד", "בְּשַׁחֲרִית", "וּבְאֶחָד", "בֵּין", "הָעַרְבַּיִם.", "זֶה", "הָיָה", "מַעֲשֶׂה", "וְשָׁאַל", "רִבִּי", "אֶלְעָזָר", "בֶּן", "תרדיון", "לַחֲכָמִים", "וְאָמְרוּ.", "אֵין", "זֶה", "יִחוּד.", "נִתְיַיחֲדָה", "עִמּוֹ", "כְּדֵי", "בְעִילָה", "חוֹשְׁשִין", "לָהּ", "מִשּׁוּם", "בְּעִילָה", "וְאֵין", "חוֹשְׁשִין", "לָהּ", "מִשּׁוּם", "קִידּוּשִׁין.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה", "אוֹמֵר.", "אַף", "חוֹשְׁשִין", "לָהּ", "מִשּׁוּם", "קִידּוּשִׁין.", "רִבִּי", "יִרְמְיָה", "פָּתַר", "מִתְנִיתָא.", "נִתְיַיחֲדָה", "עִמּוֹ", "כְּדֵי", "בְעִילָה", "חוֹשְׁשִין", "לָהּ", "מִשּׁוּם", "בְּעִילַת", "זְנוּת", "וְאֵין", "חוֹשְׁשִין", "לָהּ", "מִשּׁוּם", "קִידּוּשִׁין", "בִּבְעִילָה.", "לֹא", "נִתְיַיחֲדָה", "עִמּוֹ", "כְּדֵי", "בְעִילָה", "אֵין", "חוֹשְׁשִין", "לָהּ", "מִשּׁוּם", "כְּלוּם.", "רִבִּי", "יוֹסֵי", "פָּתַר", "לָהּ", "מַתְנִיתָא.", "נִתְיַיחֲדָה", "עִמּוֹ", "כְּדֵי", "בְעִילָה", "חוֹשְׁשִין", "לָהּ", "מִשּׁוּם", "בְּעִילַת", "זְנוּת", "וְאֵין", "חוֹשְׁשִין", "לָהּ", "מִשּׁוּם", "קִידּוּשִׁין", "בִּבְעִילָה.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה", "אוֹמֵר.", "אַף", "חוֹשְׁשִין", "מִשּׁוּם", "קִידּוּשִׁין", "בִּבְעִילָה.", "לֹא", "נִתְיַיחֲדָה", "עִמּוֹ", "כְּדֵי", "בְעִילָה", "אֵין", "חוֹשְׁשִין", "לָהּ", "מִשּׁוּם", "קִידּוּשִׁין", "בְּכֶסֶף.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה", "אוֹמֵר.", "אַף", "חוֹשְׁשִין", "לָהּ", "מִשּׁוּם", "קִידּוּשִׁין", "בְּכֶסֶף.", "אָמַר", "רִבִּי", "אָבִין.", "אַתְיָא", "דְּבֵית", "שַׁמַּי", "כְּרַבָּנִין", "וּבֵית", "הִלֵּל", "כְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה."]

def joint (morning evening : Nat) := 2 ≤ morning ∨ 2 ≤ evening

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 73).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 63).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 63).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 18).take 8 = ["נִתְיַיחֲדָה", "עִמּוֹ", "בִּפְנֵי", "שְׁנַיִם", "צְרִיכָה", "הִימֶּינּוּ", "גֵט", "שֵׁינִי."] ∧
     (words.drop 32).take 5 = ["בְּאֶחָד", "בְּשַׁחֲרִית", "וּבְאֶחָד", "בֵּין", "הָעַרְבַּיִם."] ∧
     (words.drop 47).take 3 = ["אֵין", "זֶה", "יִחוּד."]) ∧
    (a+b = 2 → (¬ joint a b ↔ a = 1 ∧ b = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold joint
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 26).take 6 = ["בְּאֶחָד", "אֵינָהּ", "צְרִיכָה", "מִמֶּנּוּ", "גֵט", "שֵׁינִי."] ∧
     (words.drop 32).take 5 = ["בְּאֶחָד", "בְּשַׁחֲרִית", "וּבְאֶחָד", "בֵּין", "הָעַרְבַּיִם."]) ∧
    (3 ≤ a+b → joint a b) := by
  refine ⟨by decide, ?_⟩
  unfold joint
  omega

end Talmud.YirmeyaAndTheTwoWitnessTimes
