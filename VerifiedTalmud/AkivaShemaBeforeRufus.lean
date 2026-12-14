import VerifiedTalmud.Catalog
/-! 5:5:6–7. The verse names heart, soul and might. Rabbi Akiva says he had loved with heart and wealth, leaving the soul. Record the relation of service stated here, which lasted twenty-two years. Elsewhere the same teaching is told of Shimon of Emmaus. -/
namespace Talmud.AkivaShemaBeforeRufus
open Catalog

def paragraph6 : List String := ["רִבִּי", "עֲקִיבָה", "הֲוָה", "מִיתְדַּיֵּן", "קוֹמֵי", "טונוסטרופוס", "הָרָשָׁע.", "אָתָת", "עָנְתָה", "דְּקִרְיַת", "שְׁמַע.", "שְׁרִי", "קְרִי", "וְגָחַךְ.", "אָמַר", "לֵיהּ", "סַבָּא", "סַבָּא.", "אוֹ", "חָרָשׁ", "אַתְּ", "אוֹ", "מְבָעֵט", "בִּייסוּרִין", "אַתְּ.", "אָמַר", "לֵיהּ", "תִּיפַּח", "רוּחֵיהּ", "דְּהַהוּא", "גַּבְרָא.", "לָא", "חָרָשׁ", "אֲנָא", "וְלָא", "מְבָעֵט", "בִּייסוּרִין", "אֲנָא.", "אֶלָּא", "כָּל", "יָמַיי", "הָיִיתִי", "קוֹרֵא", "אֶת", "הַפָּסוּק", "הַזֶּה.", "וְאָהַבְתָּ", "אֶת", "יי", "אֱלֹהֶיךָ", "בְּכָל", "לְבָבְךָ", "וּבְכָל", "נַפְשְׁךָ", "וּבְכָל", "מְאוֹדֶךָ.", "רְחַמְתֵּיהּ", "בְּכָל", "לִבִּי.", "וּרְחַמְתֵּיהּ", "בְּכָל", "מָמוֹנִי.", "וּבְכָל", "נַפְשִׁי", "לָא", "הֲוָות", "בְּדִיקָה", "לִי.", "וּכְדוֹן", "דְּמָטַת", "לִי", "בְּכָל", "נַפְשִׁי", "וְאָתָת", "עָנְתָה", "דְקִרְיַת", "שְׁמַע", "וְלָא", "אַפְלְגִית", "עֲלֵיהּ.", "בְּגִין", "כֵּן", "אֲנָא", "קְרִי", "שְׁמַע", "וְגָחִךְ."]
def paragraph7 : List String := ["נְחֶמְיָה", "עֵמֹסוֹנִי", "שִׁימֵּשׁ", "אֶת", "רִבִּי", "עֲקִיבָא", "עֶשְׂרִים", "וּשְׁתַּיִם", "שָׁנָה.", "הוּא", "הָיָה", "אוֹמֵר.", "אִתִּים", "גַּמִּין", "רִיבּוּיִין.", "אַכִין", "וְרַקִּין", "מִיעוּטִין.", "אָמַר", "לֵיהּ.", "מַהוּ", "דֵין", "דִּכְתִיב", "אֶת", "יי", "אֱלֹהֶיךָ", "תִּירָא", "וגו׳.", "אָמַר", "לֵיהּ.", "אוֹתוֹ", "וְאֶת", "תּוֹרָתוֹ."]

def words : List String := paragraph6 ++ paragraph7
abbrev served (p : Person) : Option Person := if p = «nehemiah-from-emmaus» then some «rabbi-akiva» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["עֲקִיבָה"]) else
  if p = «turnus-rufus» then decide ((words.drop 5).take 1 = ["טונוסטרופוס"]) else
  if p = «nehemiah-from-emmaus» then decide ((words.drop 86).take 2 = ["נְחֶמְיָה", "עֵמֹסוֹנִי"]) else
  false

theorem textualCase (k done : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «turnus-rufus» = true ∧
     inPassage «nehemiah-from-emmaus» = true ∧
     (words.drop 56).take 6 = ["רְחַמְתֵּיהּ", "בְּכָל", "לִבִּי.", "וּרְחַמְתֵּיהּ", "בְּכָל", "מָמוֹנִי."]) ∧
    (k = 3 → done = 2 → k - done = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «turnus-rufus» = true ∧
     inPassage «nehemiah-from-emmaus» = true ∧
     (words.drop 86).take 9 = ["נְחֶמְיָה", "עֵמֹסוֹנִי", "שִׁימֵּשׁ", "אֶת", "רִבִּי", "עֲקִיבָא", "עֶשְׂרִים", "וּשְׁתַּיִם", "שָׁנָה."]) ∧
    (served «nehemiah-from-emmaus» = some «rabbi-akiva» ∧ served «rabbi-akiva» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaShemaBeforeRufus
