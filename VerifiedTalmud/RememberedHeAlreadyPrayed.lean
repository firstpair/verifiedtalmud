import VerifiedTalmud.Catalog
/-! 21a:14–15. The first flag records an obligation to say the prayer, the second that he is in the middle of a blessing. Having prayed, he has none, and stops even there. On Shabbat the person is in principle obligated; the Sages only spared him for the honour of the day. So a blessing begun is completed. -/
namespace Talmud.RememberedHeAlreadyPrayed
open Catalog

def paragraph14 : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "היה", "עומד", "בתפלה", "ונזכר", "שהתפלל", "פוסק", "ואפילו", "באמצע", "ברכה", "איני", "והאמר", "רב", "נחמן", "כי", "הוינן", "בי", "רבה", "בר", "אבוה", "בען", "מיניה", "הני", "בני", "בי", "רב", "דטעו", "ומדכרי", "דחול", "בשבת", "מהו", "שיגמרו", "ואמר", "לן", "גומרין", "כל", "אותה", "ברכה"]
def paragraph15 : List String := ["הכי", "השתא", "התם", "גברא", "בר", "חיובא", "הוא", "ורבנן", "הוא", "דלא", "אטרחוהו", "משום", "כבוד", "שבת", "אבל", "הכא", "הא", "צלי", "ליה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev completesBlessing (obligated midBlessing : Bool) := obligated && midBlessing

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 5 = ["ואמר", "רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 3 = ["אמר", "שמואל", "היה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 3 = ["והאמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 21).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 10).take 4 = ["פוסק", "ואפילו", "באמצע", "ברכה"]) ∧
    (completesBlessing false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 44).take 5 = ["התם", "גברא", "בר", "חיובא", "הוא"]) ∧
    (completesBlessing true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RememberedHeAlreadyPrayed
