import VerifiedTalmud.Catalog
/-! 2:4:6. Track only the specific prohibition on muzzling. An independent right of a worker to eat is a different question. Read the second limit together with the first. Cut denotes the threshing case in this two-stage comparison. -/
namespace Talmud.TheOxAndTheThreshingClause
open Catalog

def words : List String := ["כְּתִיב", "לֹא", "תַחְסוֹם", "שׁוֹר", "בְּדִישׁוֹ.", "אֵין", "לִי", "אֶלָּא", "שׁוֹר", "בְּתָלוּשׁ", "וְאָדָם", "בִּמְחוּבָּר", "אָדָם", "מַהוּ", "שֶׁיֹּאכַל", "בְּתָלוּשׁ.", "מַה", "אִם", "הַשּׁוֹר", "שֶׁאֵינוֹ", "אוֹכֵל", "בִּמְחוּבָּר", "הֲרֵי", "הוּא", "אוֹכֵל", "בְּתָלוּשׁ.", "אָדָם", "שֶׁהוּא", "אוֹכֵל", "בִּמְחוּבָּר", "אֵינוֹ", "דִין", "שֶׁיֹּאכַל", "בְּתָלוּשׁ.", "תַּלְמוּד", "לוֹמַר", "לֹא", "תַחְסוֹם", "שׁוֹר", "בְּדִישׁוֹ.", "שׁוֹר", "בְּלֹא", "תַחְסוֹם", "וְאֵין", "אָדָם", "בְּלֹא", "תַחְסוֹם.", "שׁוֹר", "מַהוּ", "שֶׁיֹּאכַל", "בִּמְחוּבָּר.", "מַה", "אָדָם", "שֶׁאֵינוֹ", "אוֹכֵל", "בְּתָלוּשׁ", "אוֹכֵל", "בִּמְחוּבָּר", "שׁוֹר", "שֶׁהוּא", "אוֹכֵל", "בְּתָלוּשׁ", "אֵינוֹ", "דִין", "שֶׁיֹּאכַל", "בִּמְחוּבָּר.", "אוֹ", "מַה", "כָּאן", "בְּלֹא", "תַחְסוֹם", "אַף", "כָּאן", "בְּלֹא", "תַחְסוֹם.", "תַּלְמוּד", "לוֹמַר", "לֹא", "תַחְסוֹם", "שׁוֹר", "בְּדִישׁוֹ.", "בְּדִישׁוֹ", "אֵין", "אַתְּ", "חוֹסְמוֹ.", "אֲבָל", "חוֹסְמוֹ", "אַתְּ", "בִּמְחוּבָּר", "לְקַרְקַע."]

abbrev protected1108 (ox cut : Bool) := ox && cut

theorem textualCase (o : Bool) :
    ((words.drop 40).take 7 = ["שׁוֹר", "בְּלֹא", "תַחְסוֹם", "וְאֵין", "אָדָם", "בְּלֹא", "תַחְסוֹם."]) ∧
    (protected1108 o true = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 81).take 9 = ["בְּדִישׁוֹ", "אֵין", "אַתְּ", "חוֹסְמוֹ.", "אֲבָל", "חוֹסְמוֹ", "אַתְּ", "בִּמְחוּבָּר", "לְקַרְקַע."]) ∧
    (protected1108 o false ≠ protected1108 o true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheOxAndTheThreshingClause
