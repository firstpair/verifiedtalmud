import VerifiedTalmud.Catalog
/-! 137a:2–3. The flag marks a minor. Against the first tanna Rabbi Yehuda permits a minor, while he disqualifies a woman and a hermaphrodite. The flag marks that Rabbi Yehuda excludes the hermaphrodite from the male category. Rav Naḥman bar Yitzḥak shows this from the mishna on the red heifer; circumcision differs because “every male” is written. -/
namespace Talmud.HermaphroditeAndTheRedHeifer
open Catalog

def paragraph2 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אף", "אנן", "נמי", "תנינא", "הכל", "כשרים", "לקדש", "חוץ", "מחש\"ו", "רבי", "יהודה", "מכשיר", "בקטן", "ופוסל", "באשה", "ואנדרוגינוס", "ש\"מ"]
def paragraph3 : List String := ["ומאי", "שנא", "מילה", "משום", "דכתיב", "(בראשית", "יז,", "י)", "המול", "לכם", "כל", "זכר:"]

def words : List String := paragraph2 ++ paragraph3
abbrev fitToSanctify (p : Person) (minor : Bool) : Bool := !minor || decide (p = «rabbi-yehudah-b-ilai»)
abbrev shownFromMishna (p : Person) (hermaphroditeExcluded : Bool) : Bool := decide (p = «rav-nahman-b-yitzhak») && hermaphroditeExcluded

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 7 = ["רבי", "יהודה", "מכשיר", "בקטן", "ופוסל", "באשה", "ואנדרוגינוס"]) ∧
    (fitToSanctify «rabbi-yehudah-b-ilai» m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 5 = ["ומאי", "שנא", "מילה", "משום", "דכתיב"]) ∧
    (shownFromMishna «rav-nahman-b-yitzhak» h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HermaphroditeAndTheRedHeifer
