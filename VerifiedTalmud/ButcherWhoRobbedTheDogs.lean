import VerifiedTalmud.Catalog
/-! 2:3:8–9. The first flag marks the Day of Atonement and the second a dangerous illness. The man who was strict about uncovered drinks fell ill with fever and was seen with a flask of water on the fast; on the fast only danger permits drinking. That his fever explains the flask is the modeling assumption. The first flag marks meat sold to Jews and the second that it was torn meat, which the verse assigns to the dogs. He robbed the dogs only when both hold; so the dogs may lick his blood. Rebbi Ḥanina of Sepphoris is taken as Rabbi Ḥanina bar Ḥama, who lived there. -/
namespace Talmud.ButcherWhoRobbedTheDogs
open Catalog

def paragraph8 : List String := ["מַעֲשֶׁה", "בְחָסִיד", "אֶחָד", "שֶׁהָיָה", "מְגַלְגֵּל", "בְּגִילּוּיִם", "וְלָקָה", "בְדַלֶּקֶת.", "וְרָאוּ", "אוֹתוֹ", "יוֹשֵׁב", "וְדוֹרֵשׁ", "בְּיוֹם", "הַכִּיפּוּרִים", "וּצְלוֹחִית", "שֶׁל", "מַיִם", "בָיָדוֹ."]
def paragraph9 : List String := ["מַעֲשֶׁה", "בְטַבָּח", "אֶחָד", "בְּצִיפּוֹרִין", "שֶׁהָיָה", "מַאֲכִיל", "אֶת", "יִשְׂרָאֵל", "נְבֵילוֹת", "וּטְרֵיפוֹת.", "פַּעַם", "אַחַת", "עֶרֶב", "יוֹם", "הַכִּיפּוּרִים", "עִם", "חֲשֵׁיכָה", "שָׁתָה", "יַיִן", "הַרְבֶּה", "וְנִשְׁתַּכֵּר.", "וְעָלָה", "לָרֹאשׁ", "הַגָּג", "וְנָפַל", "וָמֵת.", "הִתְחִילוּ", "הַכְּלָבִים", "מְלַקְקִין", "בְדָמוֹ.", "אֲתוּן", "שְׁאָלוּן", "לְרִבִּי", "חֲנִינָה.", "מַהוּ", "מֵיעֲבַרְתֵּיהּ", "מִן", "קוֹמֵיהוֹן.", "אָמַר", "לָהֶן.", "כְּתִיב", "וְאַנְשֵׁי", "קוֹדֶשׁ", "תִּהְיוּן", "לִי", "וּבָשָׂר", "בַּשָּׂדֶה", "טְרֵיפָה", "לֹא", "תֹאכֵלוּ", "לַכֶּלֶב", "תַּשְׁלִיכוּן", "אֹתוֹ.", "זֶה", "גָזַל", "אֶת", "הַכְּלָבִים", "וְהֶאֱכִיל", "אֶת", "יִשְׂרָאֵל", "נְבֵילוֹת", "וּטְרֵיפוֹת.", "אַרְפּוּן", "לוֹן.", "מִדִּידְהוֹן", "אִינּוּן", "אֲכָלִין."]

def words : List String := paragraph8 ++ paragraph9
abbrev robbedDogs (servedJews tornMeat : Bool) := servedJews && tornMeat
abbrev drinksOnFast (yomKippur dangerouslyIll : Bool) := !yomKippur || dangerouslyIll

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 50).take 2 = ["לְרִבִּי", "חֲנִינָה."]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 14).take 3 = ["וּצְלוֹחִית", "שֶׁל", "מַיִם"]) ∧
    (drinksOnFast true i = i ∧ drinksOnFast false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 71).take 4 = ["זֶה", "גָזַל", "אֶת", "הַכְּלָבִים"]) ∧
    (robbedDogs s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.ButcherWhoRobbedTheDogs
