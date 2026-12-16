import VerifiedTalmud.Catalog
/-! 9:1:11. Record mandatory uprooting, leaf removal and applicability of the stated permission for later growth. Absence of that premise makes no claim about other permissions. Only the leaf instruction changes. Neither plant must be uprooted and both share the later-growth rule. -/
namespace Talmud.RegrowthAfterTheSabbaticalYear
open Catalog

def words : List String := ["אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לַעֲקוֹר", "אֶת", "הַלּוּף", "בַּשְׁבִיעִית.", "אֲבָל", "מַנִּיחוֹ", "כְּמוֹת", "שֶׁהוּא", "אִם", "צִימַּח", "מוֹצָאֵי", "שְׁבִיעִית", "מוּתָּר.", "אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לְשָׁרֵשׁ", "הַקִּינָּרִיס", "בַּשְׁבִיעִית.", "אֲבָל", "מְשַׁקֵּף", "בֶּעָלִים", "אִם", "צָמְחוּ", "מוֹצָאֵי", "שְׁבִיעִית", "מוּתָּר.", "וְלֹא", "נִמְצָא", "מְאַבֵּד", "אוֹכְלֵי", "בְהֵמָה.", "מֵאֵילֵיהֶן", "הֵן", "אֲבֵידִין."]

abbrev treatment429 (artichoke afterYear : Bool) := (false, artichoke, afterYear)

theorem textualCase (a : Bool) :
    ((words.drop 0).take 7 = ["אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לַעֲקוֹר", "אֶת", "הַלּוּף", "בַּשְׁבִיעִית."] ∧
     (words.drop 11).take 5 = ["אִם", "צִימַּח", "מוֹצָאֵי", "שְׁבִיעִית", "מוּתָּר."]) ∧
    (treatment429 false a = (false,false,a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 16).take 6 = ["אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לְשָׁרֵשׁ", "הַקִּינָּרִיס", "בַּשְׁבִיעִית."] ∧
     (words.drop 22).take 8 = ["אֲבָל", "מְשַׁקֵּף", "בֶּעָלִים", "אִם", "צָמְחוּ", "מוֹצָאֵי", "שְׁבִיעִית", "מוּתָּר."]) ∧
    ((treatment429 false a).1 = (treatment429 true a).1 ∧ (treatment429 false a).2.1 ≠ (treatment429 true a).2.1 ∧ (treatment429 false a).2.2 = (treatment429 true a).2.2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RegrowthAfterTheSabbaticalYear
