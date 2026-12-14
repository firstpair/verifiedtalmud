import VerifiedTalmud.Catalog
/-! 13:10:2–3. The first flag marks a couple from the same region, the second a move from a city mostly of Gentiles to one wholly of Jews. Within his own region he can compel her. Rebbi Levi, in the name of Rebbi Ḥama in the name of Ḥanina, derives from Lot’s fear on the mountain that a better place tests a person. Which Rebbi Ḥama is meant is not settled, so he is not linked. -/
namespace Talmud.BetterNeighborhoodTests
open Catalog

def paragraph2 : List String := ["הלכה:", "שָׁלֹשׁ", "אֲרָצוֹת", "לַנִּישּׂוּאִין", "יְהוּדָה", "וְעֵבֶר", "הַיַּרְדֵּן", "וְהַגָּלִיל", "כול.", "מַתְנִיתָא", "בְּשֶׁהָיָה", "בִיהוּדָה", "וְנָשָׂא", "אִשָּׁה", "מִגָּלִיל.", "בַּגָּלִיל", "וְנָשָׂא", "אִשָּׁה", "מִיהוּדָה.", "אֲבָל", "אִם", "הָיָה", "מִיהוּדָה", "וְנָשָׂא", "אִשָּׁה", "מִיהוּדָה.", "מִגָּלִיל", "וְנָשָׂא", "אִשָּׁה", "מִגָּלִיל.", "כּוֹפִין", "אוֹתָהּ", "לָצֵאת.", "אֲנִי", "פְלוֹנִי", "שֶׁמִּיהוּדָה", "וְנָשָׂא", "אִשָּׁה", "מִיהוּדָה", "כּוֹפִין", "אוֹתָהּ", "לָצֵאת.", "מִגָּלִיל", "אֵין", "כּוֹפִין", "אוֹתָהּ", "לָצֵאת.", "אֲנִי", "פְלוֹנִי", "שֶׁמִּגָּלִיל", "וְנָשָׂא", "אִשָּׁה", "מִגָּלִיל", "כּוֹפִין", "אוֹתָהּ", "לָצֵאת.", "מִיהוּדָה", "אֵין", "כּוֹפִין", "אוֹתָהּ", "לָצֵאת.", "תַּנֵּי.", "מוֹצִיאִין", "מֵעִיר", "שֶׁרוּבָּהּ", "גּוֹיִם", "לְעִיר", "שֶׁכּוּלָּהּ", "יִשְׂרָאֵל.", "אֲבָל", "לֹא", "מֵעִיר", "שֶׁכּוּלָּהּ", "יִשְׂרָאֵל", "לְעִיר", "שֶׁרוּבָּהּ", "גּוֹיִם."]
def paragraph3 : List String := ["וּמְנַיִין", "שֶׁהַנָּוֶה", "הַיָּפֶה", "בוֹדֵק.", "רִבִּי", "לֵוִי", "בְשֵׁם", "רִבִּי", "חָמָא", "בְשֵׁם", "חֲנִינָה.", "פֶּן", "תַּדְבָּקַנִי", "הָרָעָה", "וָמַתִי.", "בַּמִשָׁרָה", "וְסָמַךְ", "לְהֶרָה", "וְאַתְּ", "אָמַר", "אָכֵין.", "אֶלָּא", "מִכָּאן", "שֶׁנָּוֶה", "הַיָּפֶה", "בוֹדֵק."]

def words : List String := paragraph2 ++ paragraph3
abbrev compelledToMove (sameRegion moveUp : Bool) : Bool := sameRegion && !moveUp

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 81).take 3 = ["רִבִּי", "לֵוִי", "בְשֵׁם"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 36).take 5 = ["וְנָשָׂא", "אִשָּׁה", "מִיהוּדָה", "כּוֹפִין", "אוֹתָהּ"]) ∧
    (compelledToMove true false = true ∧ compelledToMove false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 77).take 3 = ["וּמְנַיִין", "שֶׁהַנָּוֶה", "הַיָּפֶה"]) ∧
    (compelledToMove s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BetterNeighborhoodTests
