import VerifiedTalmud.Catalog
/-! 49a:7–9. The flags record a boiled dish and anything eaten with bread. A true flag marks a soft gourd, a false one a hard gourd such as the physician saw in Rabbi Yirmeya’s house. -/
namespace Talmud.GourdAndThePhysician
open Catalog

def paragraph7 : List String := ["אמר", "אביי", "האי", "תנא", "כל", "מידי", "דמתאכל", "ביה", "ריפתא", "תבשיל", "קרו", "ליה", "והתניא", "הנודר", "מן", "התבשיל", "אסור", "בכל", "מיני", "תבשיל", "ואסור", "בצלי", "ובשלוק", "ובמבושל", "ואסור", "בהיטריות", "רכות", "שהחולין", "אוכלין", "בהן", "פיתן"]
def paragraph8 : List String := ["איני", "והא", "רבי", "ירמיה", "חלש", "על", "לגביה", "ההוא", "אסיא", "לאסיוה", "חזא", "קרא", "דמחת", "בביתיה", "שבקיה", "ונפק", "אמר", "מלאך", "מותא", "אית", "ליה", "לדין", "בביתיה", "ואנא", "איעול", "לאסאה", "יתיה"]
def paragraph9 : List String := ["לא", "קשיא", "הא", "ברכיכי", "הא", "באשוני", "רבא", "בר", "עולא", "אמר", "הא", "בקרא", "גופיה", "והא", "בגוויה", "דקרא", "דאמר", "רב", "יהודה", "לוליבא", "דקרא", "בסילקא", "לוליבא", "דכיתנא", "בכותחא", "ודבר", "זה", "אסור", "לאומרו", "בפני", "עם", "הארץ"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev forbiddenByVow (boiled eatenWithBread : Bool) := boiled || eatenWithBread
abbrev goodForSick (soft : Bool) := soft

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 33).take 2 = ["רבי", "ירמיה"]) else
  if p = «rava-bar-ulla» then decide ((words.drop 64).take 3 = ["רבא", "בר", "עולא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 75).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 8 = ["כל", "מידי", "דמתאכל", "ביה", "ריפתא", "תבשיל", "קרו", "ליה"]) ∧
    (forbiddenByVow false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 60).take 4 = ["הא", "ברכיכי", "הא", "באשוני"]) ∧
    (goodForSick s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GourdAndThePhysician
