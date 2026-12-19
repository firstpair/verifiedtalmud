import VerifiedTalmud.Catalog
/-! 2:11:3. Reconstruct Rabbi Yehuda’s dilemma for the singular confession, assuming its two alternatives. Either the speaker is suspect or the husband is considered alive. The branches have different obstructions. Follow the mishna and Rabbi Yehuda’s subsequent response to the anecdote. The plural wording receives different treatment regarding marriage to another person. This comparison concerns that textual distinction only. -/
namespace Talmud.TheTwoHornsOfTheSingleConfession
open Catalog

def words : List String := ["מַה", "נַפְשֵׁךְ.", "קְטָלֵיהּ.", "הֶחָשׁוּד", "עַל", "הַדָּבָר", "לֹא", "דָנוֹ", "וְלֹא", "מֵעִידוֹ.", "לֹא", "קְטָלֵיהּ.", "בַּחַיִים", "הוּא."]

def context2s11p1 : List String := ["משנה:", "הַמֵּבִיא", "גֵט", "מִמְּדִינַת", "הַיָּם", "וְאָמַר", "בְּפָנַי", "נִכְתַּב", "וּבְפָנַי", "נֶחְתַּם", "לֹא", "יִשָּׂא", "אֶת", "אִשְׁתּוֹ.", "מֵת", "הֲרַגְתִּיו", "אוֹ", "הֲרַגְנוּהוּ", "לֹא", "יִשָּׂא", "אֶת", "אִשְׁתּוֹ.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "הֲרַגְתִּיו", "לֹא", "תִינָּשֵׂא", "אִשְׁתּוֹ", "הֲרַגְנוּהוּ", "תִּינָּשֵׂא", "אִשְׁתּוֹ."]
def context2s11p4 : List String := ["הָרַגְנוּהוּ.", "מֵעַתָּה", "קְטָלֵיהּ.", "תִּינָּשֵׂא", "לַאֲחֵרִים", "וְלֹא", "לוֹ.", "אָמְרוּ", "לִפְנֵי", "רִבִּי", "יוּדָה.", "מַעֲשֶׂה", "בְּלֵיסְטֵיס", "אֶחָד", "שֶׁנִּתְפַּס", "בְּקַיְסָרִין", "שֶׁבְּקַפַּדוֹקִיָיא.", "עִם", "כְּשֶׁהוּא", "יוֹצֵא", "לִיהָרֵג", "אָמַר", "לָהֶן.", "צְאוּ", "וְאִמְּרוּ", "לְאִשְׁתּוֹ", "שֶׁלְּשִׁמְעוֹן", "בֶּן", "כָּהֲנָא", "שֶׁהָרַגְתִּיו", "בִּכְנִיסָתוֹ", "לְלוֹד.", "וּבָא", "מַעֲשֶׂה", "לִפְנֵי", "חֲכָמִים", "וְקִיְימוּ", "אֶת", "דְּבָרָיו.", "אָמַר", "לָהֶן", "רִבִּי", "יוּדָה.", "מִשָּׁם", "רְאָיָיה.", "וַהֲלֹא", "לֹא", "אָמַר", "אֶלָּא", "הָרַגְנוּהוּ."]
def obstruction (killed : Bool) := (killed, !killed)
def accepted (plural : Bool) := plural
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context2s11p1.drop 22).take 7 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "הֲרַגְתִּיו", "לֹא", "תִינָּשֵׂא", "אִשְׁתּוֹ"]) else
  false

theorem textualCase (killed : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 2 = ["מַה", "נַפְשֵׁךְ."] ∧
     (words.drop 2).take 8 = ["קְטָלֵיהּ.", "הֶחָשׁוּד", "עַל", "הַדָּבָר", "לֹא", "דָנוֹ", "וְלֹא", "מֵעִידוֹ."] ∧
     (words.drop 10).take 4 = ["לֹא", "קְטָלֵיהּ.", "בַּחַיִים", "הוּא."]) ∧
    (((obstruction killed).1 = true ∨ (obstruction killed).2 = true) ∧ (obstruction killed).1 ≠ (obstruction killed).2) := by
  refine ⟨by decide, ?_⟩
  cases killed <;> decide

theorem consequence (plural : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 8 = ["קְטָלֵיהּ.", "הֶחָשׁוּד", "עַל", "הַדָּבָר", "לֹא", "דָנוֹ", "וְלֹא", "מֵעִידוֹ."]) ∧
    (((context2s11p1.drop 29).take 3 = ["הֲרַגְנוּהוּ", "תִּינָּשֵׂא", "אִשְׁתּוֹ."] ∧ (context2s11p4.drop 45).take 5 = ["וַהֲלֹא", "לֹא", "אָמַר", "אֶלָּא", "הָרַגְנוּהוּ."]) ∧ (accepted plural ≠ accepted false ↔ plural = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases plural <;> decide

end Talmud.TheTwoHornsOfTheSingleConfession
