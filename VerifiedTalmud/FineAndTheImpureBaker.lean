import VerifiedTalmud.Catalog
/-! 5:4:3–5. The first flag marks the answer that the fine was set where they sow and eat. Only then is a purchase from the Saracens forbidden. Rabbi La distinguishes ordinary dough from heave offering. The colleagues distinguish by moistening, and the teaching cited supports them. -/
namespace Talmud.FineAndTheImpureBaker
open Catalog

def paragraph3 : List String := ["רִבִּי", "פִּינְחָס", "בָּעֵי", "בְּמַה", "קָנְסוּ.", "בְּמָקוֹם", "שֶׁזּוֹרְעִין", "וְאוֹכְלִין", "אוֹ", "בְּמָקוֹם", "שֶׁזּוֹרְעִין", "וְלֹא", "אוֹכְלִין.", "מַה", "נְפַק", "מִבֵּינֵיהוֹן.", "רָאוּ", "אוֹתוֹ", "לוֹקֵח", "מִן", "הַסִּירְקִי", "אִין", "תֵימַר", "בְּמָקוֹם", "שֶׁזּוֹרְעִין", "וְאוֹכְלִין", "רָאוּ", "אוֹתוֹ", "לוֹקֵח", "מִן", "הַסִּירְקִי", "אָסוּר.", "אִין", "תֵּימַר", "בְּמָקוֹם", "שֶׁזּוֹרְעִין", "וְאֵין", "אוֹכְלִין", "רָאוּ", "אוֹתוֹ", "לוֹקֵח", "מִן", "הַסִּירְקִי", "מוּתָּר."]
def paragraph4 : List String := ["רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה", "בָּעֵי", "עַל", "כָּל", "פִּירְקָא", "אִתְאֲמָרַת", "אוֹ", "עַל", "הָדָא", "הִילְכְתָא", "אִיתְאֲמָרַת.", "רַבָּנִין", "דְּקֵיסָרִין", "בְּשֵׁם", "רִבִּי", "יוּדָה", "בַּר", "טִיטֻס", "מִן", "מַה", "דְּלָא", "תַנִּינָן", "בְּגִיטִּין", "אֶלָּא", "הָדָא", "הִילְכְּתָא", "הָדָא", "אָמְרָה", "עַל", "הָדָא", "הִילְכְתָא", "אִתְאֲמָרַת."]
def paragraph5 : List String := ["תַּמָּן", "תַּנִּינָן", "נַחְתּוֹם", "שֶׁהוּא", "עוֹשֶׂה", "בְטוּמְאָה", "לֹא", "לָשִׁין", "וְלֹא", "עוֹרְכִין", "עִמּוֹ.", "וְתַנֵּי", "עֲלָהּ", "לֹא", "בוֹרְרִין", "וְלֹא", "טוֹחֲנִין", "וְלֹא", "מַרְקִידִין", "עִמּוֹ.", "וְהָכָא", "הוּא", "אָמַר", "הָכֵן.", "אָמַר", "רִבִּי", "לָא", "כָּאן", "לְחוּלִין", "כָּאן", "לִתְרוּמָה.", "וְהַתַּנִינָן", "נַחְתּוֹם.", "אִית", "לָךְ", "מֵימַר", "נַחְתּוֹם", "בִּתְרוּמָה.", "חֲבֵרַיָיא", "אָמְרֵי", "כָּאן", "בְּלוֹתֵת", "וְכָאן", "בִּשֶׁאֵינוֹ", "לוֹתֵת.", "מַתְנִיתָא", "מְסַיְיעָא", "לַחֲבֵרַיָיא", "אֲבָל", "מִשֶּׁתַּטִּיל", "מַיִם", "לֹא", "תִגַּע", "אֶצְלָהּ", "שֶׁאֵין", "מְחַזְּיקִין", "יְדֵי", "עוֹבְרֵי", "עֲבֵירָה."]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev purchaseForbidden (fineWhereEaten seenBuyingFromSaracens : Bool) := fineWhereEaten && seenBuyingFromSaracens
abbrev mayAssistBaker (bakesInImpurity waterAdded : Bool) := !(bakesInImpurity && waterAdded)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 0).take 2 = ["רִבִּי", "פִּינְחָס"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 44).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה"]) else
  if p = «rebbi-judah-b-titus» then decide ((words.drop 61).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "טִיטֻס"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 104).take 2 = ["רִבִּי", "לָא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rebbi-judah-b-titus» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 5).take 7 = ["בְּמָקוֹם", "שֶׁזּוֹרְעִין", "וְאוֹכְלִין", "אוֹ", "בְּמָקוֹם", "שֶׁזּוֹרְעִין", "וְלֹא"]) ∧
    (purchaseForbidden true true = true ∧ purchaseForbidden false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rebbi-judah-b-titus» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 127).take 10 = ["אֲבָל", "מִשֶּׁתַּטִּיל", "מַיִם", "לֹא", "תִגַּע", "אֶצְלָהּ", "שֶׁאֵין", "מְחַזְּיקִין", "יְדֵי", "עוֹבְרֵי"]) ∧
    (mayAssistBaker true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FineAndTheImpureBaker
