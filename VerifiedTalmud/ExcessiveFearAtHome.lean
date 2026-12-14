import VerifiedTalmud.Catalog
/-! 6b:15–17. Forbidden relations, bloodshed and desecration of Shabbat. Have you tithed, have you placed the eiruv, light the lamp. -/
namespace Talmud.ExcessiveFearAtHome
open Catalog

def paragraph15 : List String := ["אמר", "רב", "חסדא", "לעולם", "אל", "יטיל", "אדם", "אימה", "יתירה", "בתוך", "ביתו", "שהרי", "פילגש", "בגבעה", "הטיל", "עליה", "בעלה", "אימה", "יתירה", "והפילה", "כמה", "רבבות", "מישראל"]
def paragraph16 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "כל", "המטיל", "אימה", "יתירה", "בתוך", "ביתו", "סוף", "הוא", "בא", "לידי", "שלש", "עבירות", "גילוי", "עריות", "ושפיכות", "דמים", "וחילול", "שבת"]
def paragraph17 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "הא", "דאמרי", "רבנן", "שלשה", "דברים", "צריך", "אדם", "לומר", "בתוך", "ביתו", "ערב", "שבת", "עם", "חשיכה", "עשרתם", "ערבתם", "הדליקו", "את", "הנר", "צריך"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 5 = ["רב", "יהודה", "אמר", "רב", "כל"]) else
  if p = «rav» then decide ((words.drop 26).take 4 = ["אמר", "רב", "כל", "המטיל"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 47).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (relations bloodshed shabbat : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 38).take 8 = ["שלש", "עבירות", "גילוי", "עריות", "ושפיכות", "דמים", "וחילול", "שבת"]) ∧
    (relations = 1 → bloodshed = 1 → shabbat = 1 → relations + bloodshed + shabbat = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (tithe eruv lamp said : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 54).take 16 = ["שלשה", "דברים", "צריך", "אדם", "לומר", "בתוך", "ביתו", "ערב", "שבת", "עם", "חשיכה", "עשרתם", "ערבתם", "הדליקו", "את", "הנר"]) ∧
    (tithe = 1 → eruv = 1 → lamp = 1 → said = tithe + eruv + lamp → said = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ExcessiveFearAtHome
