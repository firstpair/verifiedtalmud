import VerifiedTalmud.Catalog
/-! 1:1:12–13. The flags mark a beam or lath on one side and a door frame on the other. Rebbi Joḥanan needs both; Rebbi Simeon ben Laqish permits with the beam alone. They differ exactly when the beam is there without the frame. The flags mark that the residents were warned and that they carry. Without a warning their carrying stays unwitting; Rebbi Mattaniah ties this to Rebbi Meir’s reasoning. -/
namespace Talmud.CarryingInRebbiIsaacsStreet
open Catalog

def paragraph12 : List String := ["מָבוֹי", "עָקוּם", "וּמְפוּלָּשׁ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "נוֹתֵן", "לֶחִי", "וְקוֹרָה", "מִיכָּן", "וְעוֹשֶׂה", "צוּרַת", "פֶּתַח", "מִיכָּן.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "נוֹתֵן", "לֶחִי", "אוֹ", "קוֹרָה", "וּמַתִּיר.", "עַל", "דַּעְתֵּיהּ", "דְּרֵישׁ", "לָקִישׁ.", "בִּקְשׁוּ", "לַעֲשׂוֹת", "לָהֶן", "תַּקָּנָה.", "אֵילּוּ", "מִשְׁתַּמְּשִׁין", "עַד", "מְקוֹם", "הַכּוֹתֶל", "וְאֵילּוּ", "מִשְׁתַּמְּשִׁין", "עַד", "מְקוֹם", "הַכּוֹתֶל.", "וְלֹא", "נִמְצְאוּ", "שְׁתֵּי", "רְשׁוּיוֹת", "מִשְׁתַּמְּשׁוֹת", "בִּרְשׁוּת", "אַחַת.", "אֶלָּא", "אֵילּוּ", "מִשְׁתַּמְּשׁוֹת", "דֶּרֶךְ", "עַקְמוּמִיּוּת", "וְאֵילּוּ", "מִשְׁתַּמְּשׁוֹת", "דֶּרֶךְ", "עַקְמוּמִיּוּת", "וְלֹא", "נִמְצְאוּ", "שְׁתֵּי", "רְשׁוּיוֹת", "מִשְׁתַּמְּשׁוֹת", "בִּרְשׁוּת", "הָאֲסוּרָה", "לָהֶן.", "רַב", "וּשְׁמוּאֵל.", "רַב", "כְּרִבִּי", "יוֹחָנָן", "וּשְׁמוּאֵל", "כְּרֵישׁ", "לָקִישׁ."]
def paragraph13 : List String := ["רִבִּי", "יוֹחָנָן", "וְרֵישׁ", "לָקִישׁ", "הֲווֹן", "שְׁרָיָין", "בִּשְׁקָקָה", "דְּרִבִּי", "יִצְחָק.", "רֵישׁ", "לָקִישׁ", "טִילְטֵל.", "כְּדַעְתֵּיהּ.", "רִבִּי", "יוֹחָנָן", "לֹא", "אָסַר", "וְלֹא", "טִילְטֵל.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הַנִּיחוּ", "לִבְנֵי", "מָבוֹי", "שֶׁיְּהוּ", "שׁוֹגְגִין", "וְאַל", "יְהוּ", "מֵזִידִין.", "מַה.", "טִילְטֵל", "לֹא", "טִילְטֵל.", "אִין", "תֵּימַר.", "טִילְטֵל.", "מִחְלְפָה", "שִׁיטַּת", "רִבִּי", "יוֹחָנָן.", "אִין", "תֵּימַר.", "לֹא", "טִילְטֵל.", "יוּאֲסַר", "לִבְנֵי", "הַמָּבוֹי.", "רִבִּי", "יוֹחָנָן", "בִּיטֵּל", "רְשׁוּתוֹ.", "אָמַר", "רִבִּי", "אָחָא.", "כָּף", "רֵישׁ", "לָקִישׁ", "לְרִבִּי", "יוֹחָנָן", "וְטִילְטֵל.", "אָמַר", "רִבִּי", "מַתַּנְיָה.", "וְיֵאוּת.", "מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "מֵאִיר.", "עָשׂוּ", "אוֹתוֹ", "כְשׁוֹגֵג", "אֶצֶל", "מֵזִיד.", "מַה", "טַעֲמוֹן", "דְּרַבָּנִן.", "מִכֵּיוָן", "שֶׁחֲשׁוּדִין", "הֵן", "לְטַלְטֵל.", "כְּמֵזִידִין", "הֵן.", "אָמְרִין", "לֵיהּ.", "אִין", "כֵּינִי.", "יֵעָשֶׂה", "שׂוֹנְאִין", "שֶׁל", "רִבִּי", "יוֹחָנָן", "כִּצְדוּקִי", "אֶצֶל", "בְּנֵי", "הַמָּבוֹי", "וְיוּאָסַר", "לִבְנֵי", "הַמָּבוֹי.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "צְדוּקִי", "חָשׁוּד", "לְטַלְטֵל.", "וָכָא", "מָה", "אִית", "לָךְ.", "מַה", "נְפַק", "מִבֵּינֵיהוֹן.", "הָיָה", "עָשׂוּי", "כְּמִין", "כִי.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "נוֹתֵן", "לֶחִי", "וְקוֹרָה", "מִיכָּן", "וְעוֹשֶׂה", "צוּרַת", "פֶּתַח", "מִיכָּן.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "אֲפִילוּ", "כַמָּה", "קוֹרוֹת", "אֵינָן", "מַתִּירִין", "אוֹתוֹ."]

def words : List String := paragraph12 ++ paragraph13
abbrev permitsYohanan (beam frame : Bool) : Bool := beam && frame
abbrev permitsLaqish (beam frame : Bool) : Bool := beam
abbrev intentional (warned carries : Bool) : Bool := warned && carries

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 72).take 3 = ["רִבִּי", "יוֹחָנָן", "וְרֵישׁ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 74).take 3 = ["וְרֵישׁ", "לָקִישׁ", "הֲווֹן"]) else
  if p = «rav» then decide ((words.drop 66).take 3 = ["רַב", "כְּרִבִּי", "יוֹחָנָן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 69).take 2 = ["וּשְׁמוּאֵל", "כְּרֵישׁ"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 78).take 2 = ["בִּשְׁקָקָה", "דְּרִבִּי"]) else
  if p = «rabbi-meir» then decide ((words.drop 138).take 2 = ["טַעֲמֵיהּ", "דְּרִבִּי"]) else
  false

theorem textualCase (b f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 5 = ["נוֹתֵן", "לֶחִי", "אוֹ", "קוֹרָה", "וּמַתִּיר."]) ∧
    ((permitsLaqish b f = true ∧ permitsYohanan b f = false) ↔ (b = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

theorem consequence (w c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 94).take 6 = ["הַנִּיחוּ", "לִבְנֵי", "מָבוֹי", "שֶׁיְּהוּ", "שׁוֹגְגִין", "וְאַל"]) ∧
    (intentional w c = true ↔ w = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.CarryingInRebbiIsaacsStreet
