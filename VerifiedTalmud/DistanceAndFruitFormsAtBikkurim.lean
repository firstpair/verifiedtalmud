import VerifiedTalmud.Catalog
/-! 3:3:1–2. Use the quality criterion for proximity. Both members of the basket change together from fresh to dried forms. Compare the two named sources in the halakha. A cake from Qeila is accepted and one from Bostra is excluded even though dried figs appear in the distant basket. -/
namespace Talmud.DistanceAndFruitFormsAtBikkurim
open Catalog

def paragraph1 : List String := ["משנה:", "הַקְּרוֹבִים", "מְבִיאִין", "תְּאֵינִים", "וַעֲנָבִים", "וְהָרְחוֹקִים", "מְבִיאִין", "גְּרוֹגְּרוֹת", "וְצִימּוּקִים.", "וְהַשּׁוֹר", "הוֹלֵךְ", "לִפְנֵיהֶן", "וְקַרְנָיו", "מְצוּפּוֹת", "זָהָב", "וַעֲטָרָה", "שֶׁלְזַיִת", "בְּרֹאשׁוֹ.", "הֶחָלִיל", "מַכֶּה", "לִפְנֵיהֶן", "עַד", "שֶׁהֵן", "מַגִּיעִין", "קָרוֹב", "לִירוּשָׁלֵם.", "הִגִּיעוּ", "קָרוֹב", "לִירוּשָׁלֵם", "שָׁלְחוּ", "לִפְנֵיהֶן", "וְעִיטְּרוּ", "אֶת", "בִּיכּוּרֵיהֶן.", "הַפַּחוֹת", "הַסְּגָנִים", "וְהַגִּזְבָּרִים", "יוֹצְאִין", "לִקְרָאתָן.", "לְפִי", "כְבוֹד", "הַנִּכְנָסִין", "הָיוּ", "יוֹצְאִין.", "כָּל", "בַּעֲלֵי", "אוּמָּנִיּוֹת", "שֶׁבִּירוּשָׁלֵם", "עוֹמְדִים", "בִּפְנֵיהֶן", "וְשׁוֹאֲלִין", "בִּשְׁלוֹמָם", "אַחֵינוּ", "אַנְשֵׁי", "מָקוֹם", "פְּלוֹנִי", "בָּאתֶם", "בְּשָׁלוֹם."]
def paragraph2 : List String := ["הלכה:", "עַד", "הֵיכָן.", "עַד", "כְּדֵי", "שֶׁהוּא", "יָכוֹל", "לִתְרוֹם", "מִן", "הַמּוּבְחָר.", "בִּיקֵּשׁ", "לְהָבִיא", "דְבֵילָה.", "נֹאמַר", "אִם", "הָיְתָה", "קְעִילִית", "מֵבִיא.", "אִם", "הָיְתָה", "בוֹצְרִית", "אֵינוֹ", "מֵבִיא."]

def words : List String := paragraph1 ++ paragraph2
inductive Produce159 where | figs | grapes | driedFigs | raisins deriving DecidableEq
open Produce159
abbrev basket159 (nearby : Bool) := if nearby then (figs, grapes) else (driedFigs, raisins)
abbrev cake159 (qeila : Bool) := if qeila then true else false

theorem textualCase (n : Bool) :
    ((words.drop 1).take 8 = ["הַקְּרוֹבִים", "מְבִיאִין", "תְּאֵינִים", "וַעֲנָבִים", "וְהָרְחוֹקִים", "מְבִיאִין", "גְּרוֹגְּרוֹת", "וְצִימּוּקִים."] ∧
     (words.drop 61).take 7 = ["עַד", "כְּדֵי", "שֶׁהוּא", "יָכוֹל", "לִתְרוֹם", "מִן", "הַמּוּבְחָר."]) ∧
    (((basket159 n).1 = figs ↔ (basket159 n).2 = grapes) ∧ (basket159 n = (driedFigs,raisins) ↔ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    ((words.drop 68).take 3 = ["בִּיקֵּשׁ", "לְהָבִיא", "דְבֵילָה."] ∧
     (words.drop 72).take 4 = ["אִם", "הָיְתָה", "קְעִילִית", "מֵבִיא."] ∧
     (words.drop 76).take 5 = ["אִם", "הָיְתָה", "בוֹצְרִית", "אֵינוֹ", "מֵבִיא."]) ∧
    ((basket159 false).1 = driedFigs ∧ cake159 true = true ∧ cake159 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DistanceAndFruitFormsAtBikkurim
