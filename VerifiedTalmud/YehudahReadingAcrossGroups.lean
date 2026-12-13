import VerifiedTalmud.Catalog
/-! 25b:11. For a person facing an unclothed Israelite while reciting the Shema, the initial prohibition is preserved. The comparison isolates this one impediment. The rejected analogy and Rav Yehudah’s conclusion differ only when the person in view is unclothed and is not an Israelite. -/
namespace Talmud.YehudahReadingAcrossGroups
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "עכו\"ם", "ערום", "אסור", "לקרות", "ק\"ש", "כנגדו", "מאי", "איריא", "עכו\"ם", "אפילו", "ישראל", "נמי", "ישראל", "פשיטא", "ליה", "דאסור", "אלא", "עכו\"ם", "אצטריכא", "ליה", "מהו", "דתימא", "הואיל", "וכתיב", "בהו", "(יחזקאל", "כג,", "כ)", "אשר", "בשר", "חמורים", "בשרם", "אימא", "כחמור", "בעלמא", "הוא", "קמ\"ל", "דאינהו", "נמי", "איקרו", "ערוה", "דכתיב", "(בראשית", "ט,", "כג)", "וערות", "אביהם", "לא", "ראו:"]

def narrow (exposed israelite : Bool) := exposed && israelite
def extendedRule (exposed : Bool) := exposed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (exposed : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 3 = ["אפילו", "ישראל", "נמי"] ∧
     (words.drop 21).take 2 = ["אצטריכא", "ליה"]) ∧
    (narrow exposed true = extendedRule exposed) := by
  refine ⟨by decide, ?_⟩
  cases exposed <;> decide

theorem consequence (exposed israelite : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 35).take 4 = ["אימא", "כחמור", "בעלמא", "הוא"] ∧
     (words.drop 40).take 4 = ["דאינהו", "נמי", "איקרו", "ערוה"]) ∧
    (narrow exposed israelite ≠ extendedRule exposed ↔ exposed = true ∧ israelite = false) := by
  refine ⟨by decide, ?_⟩
  cases exposed <;> cases israelite <;> decide

end Talmud.YehudahReadingAcrossGroups
