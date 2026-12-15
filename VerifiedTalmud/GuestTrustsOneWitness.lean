import VerifiedTalmud.Catalog
/-! 4:5:1–2. The flags mark that the buyer is a stranger to the town and that someone vouched for the seller. A visitor who asks who is trustworthy may rely on one who says “so-and-so is trustworthy”. Rebbi Joḥanan: they were lenient with the guest because of his livelihood; one who is not a guest gains no such leniency. -/
namespace Talmud.GuestTrustsOneWitness
open Catalog

def paragraph1 : List String := ["משנה:", "הַנִּכְנַס", "לְעִיר", "וְאֵינוֹ", "מַכִּיר", "אָדָם", "שָׁם", "וְאָמַר", "מִי", "כַּאן", "נֶאֱמָן", "וּמִי", "כַּאן", "מְעַשֵּׂר.", "אָמַר", "לוֹ", "אֶחָד", "אֲנִי", "אֵינִי", "נֶאֱמָן", "אִישׁ", "פְּלוֹנִי", "נֶאֱמָן", "הֲרֵי", "זֶה", "נֶאֱמָן.", "הָלַךְ", "וְלָקַח", "הִימֶּינּוּ.", "אָמַר", "לָהֶן", "מִי", "כַּאן", "מוֹכֵר", "יָשָׁן", "אָמַר", "לוֹ", "מִי", "שֶׁשָּׁלְחָךְ", "אֶצְלִי", "אַף", "עַל", "פִּי", "שֶׁהֵן", "כְּגוֹמְלִין", "זֶה", "אֶת", "זֶה", "הֲרֵי", "אֵילוּ", "נֶאֱמָנִין.", "הַחַמָּרִים", "שֶׁנִּכְנְסוּ", "לָעִיר", "אָמַר", "אֶחָד", "מֵהֶן", "שֶׁלִּי", "חָדָשׁ", "וְשֶׁל", "חֲבֵירִי", "יָשָׁן.", "שֶׁלִּי", "אֵינוֹ", "מְתוּקָּן", "וְשֶׁל", "חֲבֵירִי", "מְתוּקָּן", "אֵינָן", "נֶאֱמָנִין.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "נֶאֱמָנִין."]
def paragraph2 : List String := ["הלכה:", "וְעֵד", "אֶחָד", "נֶאֱמָן.", "אָמַר", "רִבִּי", "יוֹחָנָן", "קַל", "הֵיקִלוּ", "בָּאַכְסְנַאי", "מִפְּנֵי", "חַיֵּי", "נֶפֶשׁ."]

def words : List String := paragraph1 ++ paragraph2
abbrev trusted (isGuest vouched : Bool) : Bool := isGuest && vouched

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 79).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 5 = ["אִישׁ", "פְּלוֹנִי", "נֶאֱמָן", "הֲרֵי", "זֶה"]) ∧
    (trusted true true = true ∧ trusted g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 81).take 5 = ["קַל", "הֵיקִלוּ", "בָּאַכְסְנַאי", "מִפְּנֵי", "חַיֵּי"]) ∧
    (trusted false v = false ∧ trusted true true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GuestTrustsOneWitness
