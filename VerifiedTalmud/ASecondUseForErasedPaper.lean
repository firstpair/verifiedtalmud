import VerifiedTalmud.Catalog
/-! 8:2:6. Read the two stated uses as independent sufficient conditions. Measure the unused part by the number of letters it can hold. Do not assume the fragment is large enough to cover a vial. Compare a used receipt that can be shown again with a fragment too small to cover the vial but able to hold two letters. Use the first showing as the condition under which another use can change the receipt decision. -/
namespace Talmud.ASecondUseForErasedPaper
open Catalog

def words : List String := ["נְיָיר", "מָחוּק.", "תַּנֵּי.", "אִם", "יֵשׁ", "בּוֹ", "חָלָק", "כְּדֵי", "לִכְתוֹב", "שָׁתֵי", "אוֹתוֹת", "חַיָיב."]
def context8s2p1 : List String := ["משנה:", "הַמּוֹצִיא", "חֶבֶל", "כְּדֵי", "לַעֲשׂוֹת", "מִמֶּנּוּ", "אוֹזֶן", "לַקוּפָּה.", "גֶּמִי", "כְּדֵי", "לַעֲשׂוֹת", "תְּלַאי", "לְנָפָה", "וְלִכְבָרָה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כְּדֵי", "לַעֲשׂוֹת", "מִמֶּנּוּ", "מִידַּת", "מִנְעָל", "לַקָּטָן.", "נְיָיר", "כְּדֵי", "לִכְתּוֹב", "עָלָיו", "קֶשֶׁר", "מוֹכְסִין.", "הַמּוֹצִיא", "קֶשֶׁר", "מוֹכְסִין", "חַיָיב.", "נְיָיר", "מָחוּק", "כְּדֵי", "לִכְרֹךְ", "עַל", "פִּי", "צְלוֹחִית", "קְטַנָּה", "שֶׁל", "פָּלְיָיטוֹן:"]
def context8s2p5 : List String := ["הַמּוֹצִיא", "קֶשֶׁר", "מוֹכְסִין.", "תַּנֵּי.", "הוֹצִיא", "קֶשֶׁר", "מוֹכְסִין.", "עַד", "שֶׁלֹּא", "הַרְאֵהוּ", "לְמוֹכָס", "חַיָיב.", "מִשֵּׁהַרְאֵהוּ", "לְמוֹכָס", "פָּטוּר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "אַף", "מִשֵּׁהַרְאֵהוּ", "לְמוֹכָס", "חַיָיב.", "שֶׁהוּא", "רָאוּי", "לְהַרְאוֹתוֹ", "לְמוֹכָס", "אַחֵר.", "הוֹצִיא", "שְׁטַר", "חוֹב.", "עַד", "שֶׁלֹּא", "הַרְאֵהוּ", "לְבַעַל", "חוֹב", "חַיָיב.", "מִשֵּׁהַרְאֵהוּ", "לְבַעַל", "חוֹב", "פָּטוּר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "אַף", "מִשֵּׁהַרְאֵהוּ", "לְבַעַל", "חוֹב", "חַיָיב.", "שֶׁהוּא", "רָאוּי", "לְהַרְאוֹתוֹ", "לְבַעַל", "חוֹב", "אַחֵר."]


abbrev enough (letters : Nat) (wraps : Bool) := wraps = true ∨ 2 ≤ letters
def receipt (shown another : Bool) := !shown || another

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context8s2p5.drop 15).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר."]) else
  false

theorem spaceForWriting (n : Nat) (w : Bool) :
    ((context8s2p1.drop 33).take 10 = ["נְיָיר", "מָחוּק", "כְּדֵי", "לִכְרֹךְ", "עַל", "פִּי", "צְלוֹחִית", "קְטַנָּה", "שֶׁל", "פָּלְיָיטוֹן:"] ∧
     (words.drop 3).take 9 = ["אִם", "יֵשׁ", "בּוֹ", "חָלָק", "כְּדֵי", "לִכְתוֹב", "שָׁתֵי", "אוֹתוֹת", "חַיָיב."]) ∧
    ((enough n w ∧ w = false) ↔ 2 ≤ n ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> simp [enough]

theorem residualUse (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context8s2p5.drop 18).take 9 = ["אַף", "מִשֵּׁהַרְאֵהוּ", "לְמוֹכָס", "חַיָיב.", "שֶׁהוּא", "רָאוּי", "לְהַרְאוֹתוֹ", "לְמוֹכָס", "אַחֵר."] ∧
     (words.drop 0).take 2 = ["נְיָיר", "מָחוּק."] ∧
     (words.drop 3).take 9 = ["אִם", "יֵשׁ", "בּוֹ", "חָלָק", "כְּדֵי", "לִכְתוֹב", "שָׁתֵי", "אוֹתוֹת", "חַיָיב."]) ∧
    ((receipt s true ≠ receipt s false ↔ s = true) ∧ enough 2 false ∧ ¬enough 1 false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ASecondUseForErasedPaper
