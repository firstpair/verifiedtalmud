import VerifiedTalmud.Catalog
/-! 9:1:13–14. The report distinguishes a momentary absence from a prolonged one. The answer to the objection also distinguishes gold and linen garments. If a thread already rises onto the body the initial permission does not apply. The decree also covers the risk before that happens. -/
namespace Talmud.TwoIntervalsAndTheThreadOfKilayim
open Catalog

def paragraph13 : List String := ["תַּנֵּי", "אֵין", "עֲרַאי", "בְּכִלְאַיִם", "בְּבֵית", "הַמִּקְדָּשׁ.", "וְהָא", "תַנֵּי", "כֹּהֵן", "שֶׁיָּצָא", "לְדַבֵּר", "עִם", "חֲבֵירוֹ", "אִם", "הִפְלִיגוֹ", "טָעוּן", "טְבִילָה", "אִם", "לְשָׁעָה", "טָעוּן", "קִידּוּשׁ", "יָדַיִם", "וְרַגְלַיִם.", "כָּאן", "בְבִגְדֵּי", "זָהָב", "כָּאן", "בְבִגְדֵּי", "לָבָן."]
def paragraph14 : List String := ["לֹא", "יַעֲלֶה", "עָלֶיךָ", "מוּתָּר", "לְהַצִּיעוֹ", "תַחְתֶּיךָ", "אֲבָל", "אָמְרוּ", "חֲכָמִים", "לֹא", "יַעֲשֶׂה", "כֵן", "שֶׁלֹּא", "תְהֵא", "נִימָא", "אַחַת", "עוֹלָה", "עַל", "בְּשָׂרוֹ."]

def words : List String := paragraph13 ++ paragraph14
abbrev return506 (brief : Bool) := if brief then "wash hands and feet" else "immerse"
abbrev under506 (decree thread : Bool) := !thread && !decree

theorem textualCase  :
    ((words.drop 13).take 10 = ["אִם", "הִפְלִיגוֹ", "טָעוּן", "טְבִילָה", "אִם", "לְשָׁעָה", "טָעוּן", "קִידּוּשׁ", "יָדַיִם", "וְרַגְלַיִם."] ∧
     (words.drop 23).take 6 = ["כָּאן", "בְבִגְדֵּי", "זָהָב", "כָּאן", "בְבִגְדֵּי", "לָבָן."]) ∧
    (return506 true = "wash hands and feet" ∧ return506 false = "immerse") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 29).take 6 = ["לֹא", "יַעֲלֶה", "עָלֶיךָ", "מוּתָּר", "לְהַצִּיעוֹ", "תַחְתֶּיךָ"] ∧
     (words.drop 41).take 7 = ["שֶׁלֹּא", "תְהֵא", "נִימָא", "אַחַת", "עוֹלָה", "עַל", "בְּשָׂרוֹ."]) ∧
    (under506 false t ≠ under506 true t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoIntervalsAndTheThreadOfKilayim
