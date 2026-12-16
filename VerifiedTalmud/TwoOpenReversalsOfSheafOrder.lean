import VerifiedTalmud.Catalog
/-! 6:3:4. The outside-to-inside direction counts as a row. Let the answer to the reverse question vary. Use independent answers for the horizontal and vertical questions. The top-to-bottom direction is affirmed like outside-to-inside. -/
namespace Talmud.TwoOpenReversalsOfSheafOrder
open Catalog

def words : List String := ["הָיָה", "עוֹמֶר", "אֶחָד", "גָּדוֹל", "עִימֵּר", "צַד", "הַחִיצוֹן", "בְּצַד", "הַפְּנִימִי", "נִידּוֹן", "כְּשׁוּרָה.", "עִימֵּר", "צַד", "הַפְּנִימִי", "בְּצַד", "הַחִיצוֹן", "מַהוּ", "שֶׁיִּדּוֹן", "כְּשׁוּרָה.", "עִימֵּר", "צַד", "הָעֶלְיוֹן", "בְּצַד", "הַתַּחְתּוֹן", "נִידּוֹן", "כְּשׁוּרָה.", "עִימֵּר", "הַתַּחְתּוֹן", "בְּצַד", "הָעֶלְיוֹן", "מַהוּ", "שֶׁיִּדּוֹן", "כְּשׁוּרָה."]

abbrev row407 (reverse answer : Bool) := !reverse || answer

theorem textualCase (r : Bool) :
    ((words.drop 4).take 7 = ["עִימֵּר", "צַד", "הַחִיצוֹן", "בְּצַד", "הַפְּנִימִי", "נִידּוֹן", "כְּשׁוּרָה."] ∧
     (words.drop 11).take 8 = ["עִימֵּר", "צַד", "הַפְּנִימִי", "בְּצַד", "הַחִיצוֹן", "מַהוּ", "שֶׁיִּדּוֹן", "כְּשׁוּרָה."]) ∧
    (row407 r true ≠ row407 r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 19).take 7 = ["עִימֵּר", "צַד", "הָעֶלְיוֹן", "בְּצַד", "הַתַּחְתּוֹן", "נִידּוֹן", "כְּשׁוּרָה."] ∧
     (words.drop 26).take 7 = ["עִימֵּר", "הַתַּחְתּוֹן", "בְּצַד", "הָעֶלְיוֹן", "מַהוּ", "שֶׁיִּדּוֹן", "כְּשׁוּרָה."]) ∧
    (row407 false a = row407 false b ∧ (row407 true a = row407 true b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoOpenReversalsOfSheafOrder
