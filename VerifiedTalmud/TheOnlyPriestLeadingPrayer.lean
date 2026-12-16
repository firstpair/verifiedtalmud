import VerifiedTalmud.Catalog
/-! 5:4:1. The leader who is the only priest needs assurance of his return to prayer. The second coordinate marks the stated exception alone. Keep the response and raising the hands separate. The exception in the second clause leaves the first instruction unchanged. -/
namespace Talmud.TheOnlyPriestLeadingPrayer
open Catalog

def words : List String := ["משנה:", "הָעוֹבֵר", "לִפְנֵי", "הַתֵּיבָה", "לֹא", "יַעֲנֶה", "אַחַר", "הַכֹּהֲנִים", "אָמֵן", "מִפְּנֵי", "הַטֵּירוּף.", "וְאִם", "אֵין", "שָׁם", "כֹּהֵן", "אֶלָּא", "הוּא", "לֹא", "יִשָּׂא", "אֶת", "כַּפָּיו.", "וְאִם", "הֻבְטַחְתּוֹ", "שֶׁהוּא", "נוֹשֵׂא", "אֶת", "כַּפָּיו", "וְחוֹזֵר", "לִתְפִילָּתוֹ", "רְשָׁאִי."]

abbrev exception1018 (sole resume : Bool) := sole && resume
abbrev actions1018 (sole resume : Bool) := (false, exception1018 sole resume)

theorem textualCase (r : Bool) :
    ((words.drop 11).take 10 = ["וְאִם", "אֵין", "שָׁם", "כֹּהֵן", "אֶלָּא", "הוּא", "לֹא", "יִשָּׂא", "אֶת", "כַּפָּיו."] ∧
     (words.drop 21).take 9 = ["וְאִם", "הֻבְטַחְתּוֹ", "שֶׁהוּא", "נוֹשֵׂא", "אֶת", "כַּפָּיו", "וְחוֹזֵר", "לִתְפִילָּתוֹ", "רְשָׁאִי."]) ∧
    ((actions1018 true r).2 = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s r : Bool) :
    ((words.drop 4).take 7 = ["לֹא", "יַעֲנֶה", "אַחַר", "הַכֹּהֲנִים", "אָמֵן", "מִפְּנֵי", "הַטֵּירוּף."]) ∧
    ((actions1018 s r).1 = false ∧ ((actions1018 s r).1 ≠ (actions1018 s r).2 ↔ s = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.TheOnlyPriestLeadingPrayer
