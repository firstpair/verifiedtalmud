import VerifiedTalmud.Catalog
/-! 2:1:3. Read the pressing foliage as coming from the indicated sides of the fence. Restrict to the passage’s tree cases. For two adjacent stands a division yields two units and a continuous stand one. Compare adding right-side foliage with the left side fixed. -/
namespace Talmud.BranchesMeetingOverTheFence
open Catalog

def words : List String := ["וְאֵינוֹ", "מְחוּבָּר.", "וְאִין", "תֵּימַר", "מְחוּבָּר", "הוּא", "אֲפִילוּ", "שְׂדֵה", "הָאִילָּן", "מַפְסִיק.", "דְּתַנֵּינָן", "תַּמָּן", "הַכֹּל", "מַפְסִיק", "לִזְרָעִים", "וְאֵינוֹ", "מַפְסִיק", "לְאִילָּן", "אֶלָּא", "גֶדֶר.", "הָא", "גֶדֶר", "מְחוּבָּר", "וְאֵינוֹ", "מְחוּבָּר.", "אִין", "תֵּימַר", "מְחוּבָּר", "אֲפִילוּ", "שֵׂעָר", "כּוֹתֵשׁ", "לֹא", "מַפְסִיק", "דְּתַנֵּינָן", "שֵׁעָר", "כּוֹתֵשׁ", "אֵינוֹ", "מַפְסִיק", "אֶלָּא", "נוֹתֵן", "פֵּיאָה", "לַכֹּל.", "הָדָא", "אָמְרָה", "שֶׁאֵינוֹ", "מְחוּבָּר.", "אִין", "תֵּימַר", "מְחוּבָּר", "הוּא", "אֲפִילוּ", "מִצַּד", "אֶחָד", "מַפְסִיק", "דְּתַנִּי", "אִם", "הָיָה", "שֵׂעָר", "כּוֹתֵשׁ", "מִיכָּן", "וּמִיכָּן", "אֵינוֹ", "מַפְסִיק.", "הָא", "מִצַּד", "אֶחָד", "מַפְסִיק."]

abbrev separates1805 (fence left right : Bool) := fence && !(left && right)

theorem textualCase (a b : Bool) :
    ((words.drop 15).take 5 = ["וְאֵינוֹ", "מַפְסִיק", "לְאִילָּן", "אֶלָּא", "גֶדֶר."] ∧
     (words.drop 55).take 8 = ["אִם", "הָיָה", "שֵׂעָר", "כּוֹתֵשׁ", "מִיכָּן", "וּמִיכָּן", "אֵינוֹ", "מַפְסִיק."] ∧
     (words.drop 63).take 4 = ["הָא", "מִצַּד", "אֶחָד", "מַפְסִיק."]) ∧
    (separates1805 true a b = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (f a : Bool) :
    ((words.drop 34).take 8 = ["שֵׁעָר", "כּוֹתֵשׁ", "אֵינוֹ", "מַפְסִיק", "אֶלָּא", "נוֹתֵן", "פֵּיאָה", "לַכֹּל."] ∧
     (words.drop 63).take 4 = ["הָא", "מִצַּד", "אֶחָד", "מַפְסִיק."]) ∧
    (separates1805 f a false ≠ separates1805 f a true ↔ f = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

end Talmud.BranchesMeetingOverTheFence
