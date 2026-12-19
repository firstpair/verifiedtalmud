import VerifiedTalmud.Catalog
/-! 5:5:1. Apply the owner’s festival boundary to the tangible coal. For the location test, a flame does not inherit that restriction. Preserve the negative in this Mishnah and the positive for consecrated charcoal in the next paragraph. Both prohibit benefit from the flame without imposing misuse liability for it. -/
namespace Talmud.CoalAndFlameTwoReadings
open Catalog

def words : List String := ["משנה:", "הַגַּחֶלֶת", "כְּרַגְלֵי", "הַבְּעָלִים.", "וְשַׁלְהֶבֶת", "בְּכָל", "מָקוֹם.", "הַגַּחֶלֶת", "שֶׁל", "הֶקְדֵּשׁ", "אֵין", "מוֹעֲלִין", "בָּהּ.", "וְהַשַּׁלְהֶבֶת", "לֹא", "נֶהֱנִין", "וְלֹא", "מוֹעֲלִין."]

def context5s5p2 : List String := ["הלכה:", "חֲמִשָּׁה", "דְבָרִים", "נֶאֶמְרוּ", "בַגַּחֶלֶת.", "וַחֲמִשָּׁה", "בַשַּׁלְהֶבֶת.", "גַּחֶלֶת", "שֶׁל", "הֶקְדֵּשׁ", "מוֹעֲלִין", "בָּהּ.", "וְהַשַּׁלְהֶבֶת", "לֹא", "נֶהֱנִין", "וְלֹא", "מוֹעֲלִין.", "גַּחֶלֶת", "שֶׁל", "עֲבוֹדָה", "זָרָה", "אֲסוּרָה.", "וְהַשַּׁלְהֶבֶת", "מוּתֶּרֶת.", "הַמּוּדָּר", "הֲנָיָיה", "מֵחֲבֵירוֹ", "אָסוּר", "בְּגַחַלְּתּוֹ", "וּמוּתָּר", "בְּשַׁלְהֶבָתוֹ.", "הַמּוֹצִיא", "אֶת", "הַגַּחֶלֶת", "לִרְשׁוּת", "הָרַבִּים", "חַיָיב", "וְהַשַּׁלְהֶבֶת", "פָּטוּר.", "וּמְבָרְכִין", "עַל", "הַשַּׁלְהֶבֶת", "וְאֵין", "מְבָרְכִין", "עַל", "הַגַּחֶלֶת.", "רַב", "חִיָיה", "בַּר", "אַשִּׁי", "בְשֵׁם", "רַב.", "אִם", "הָיוּ", "הַגְּחָלִים", "לוֹחֲשׁוֹת", "מְבָרְכִין.", "רִבִּי", "יוֹחָנָן", "דְּקַצִיּוֹן", "בְּשֵׁם", "רִבִּי", "נָחוּם", "בֵּירִבִּי", "סִימַאי.", "וּבִלְבָד", "בְּנִקְטֶפֶת."]
def boundToOwner (coal : Bool) := coal
def misuse (later coal : Bool) := later && coal

theorem textualCase (c inside : Bool) :
    ((words.drop 1).take 6 = ["הַגַּחֶלֶת", "כְּרַגְלֵי", "הַבְּעָלִים.", "וְשַׁלְהֶבֶת", "בְּכָל", "מָקוֹם."]) ∧
    ((boundToOwner c && !inside) = true ↔ c = true ∧ inside = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases inside <;> decide

theorem consequence (c : Bool) :
    ((words.drop 7).take 6 = ["הַגַּחֶלֶת", "שֶׁל", "הֶקְדֵּשׁ", "אֵין", "מוֹעֲלִין", "בָּהּ."] ∧
     (words.drop 13).take 5 = ["וְהַשַּׁלְהֶבֶת", "לֹא", "נֶהֱנִין", "וְלֹא", "מוֹעֲלִין."]) ∧
    (((context5s5p2.drop 7).take 5 = ["גַּחֶלֶת", "שֶׁל", "הֶקְדֵּשׁ", "מוֹעֲלִין", "בָּהּ."] ∧ (context5s5p2.drop 12).take 5 = ["וְהַשַּׁלְהֶבֶת", "לֹא", "נֶהֱנִין", "וְלֹא", "מוֹעֲלִין."]) ∧ (misuse false c ≠ misuse true c ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CoalAndFlameTwoReadings
