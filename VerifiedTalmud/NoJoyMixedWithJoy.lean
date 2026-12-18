import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8b:7–9. Virgins, widows and levirate marriage, one each. Remarrying one’s divorced wife is allowed. Reason 1 is that one joy is not mixed with another, reported by Rav Yehuda from Shmuel and by Rabbi Elazar from Rabbi Oshaya, or by another version from Rabbi Ḥanina. Reason 2 is Rabba bar Rav Huna’s, that he would leave the joy of the Festival for that of his wife. Rabbi Elazar is taken as ben Pedat. -/
namespace Talmud.NoJoyMixedWithJoy
open Catalog

def paragraph7 : List String := ["מתני׳", "אין", "נושאין", "נשים", "במועד", "לא", "בתולות", "ולא", "אלמנות", "ולא", "מייבמין", "מפני", "ששמחה", "היא", "לו", "אבל", "מחזיר", "הוא", "את", "גרושתו"]
def paragraph8 : List String := ["ועושה", "אשה", "תכשיטיה", "במועד", "רבי", "יהודה", "אומר", "לא", "תסוד", "מפני", "שניוול", "הוא", "לה", "ההדיוט", "תופר", "כדרכו", "והאומן", "מכליב", "ומסרגין", "את", "המטות", "רבי", "יוסי", "אומר", "ממתחין:"]
def paragraph9 : List String := ["גמ׳", "וכי", "שמחה", "היא", "לו", "מאי", "הוי", "אמר", "רב", "יהודה", "אמר", "שמואל", "וכן", "אמר", "רבי", "אלעזר", "אמר", "רבי", "אושעיא", "ואמרי", "לה", "אמר", "ר'", "אלעזר", "אמר", "ר'", "חנינא", "לפי", "שאין", "מערבין", "שמחה", "בשמחה", "רבה", "בר", "[רב]", "הונא", "אמר", "מפני", "שמניח", "שמחת", "הרגל", "ועוסק", "בשמחת", "אשתו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev reason (p : Person) : Nat := if p = «shmuel-(amora)» ∨ p = «rabbi-oshaya» then 1 else if p = «rabbah-b-rav-huna» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 5 = ["רבי", "יהודה", "אומר", "לא", "תסוד"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 41).take 4 = ["רבי", "יוסי", "אומר", "ממתחין:"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 52).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 55).take 3 = ["אמר", "שמואל", "וכן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 58).take 6 = ["אמר", "רבי", "אלעזר", "אמר", "רבי", "אושעיא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 62).take 2 = ["רבי", "אושעיא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 77).take 2 = ["רבה", "בר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((paragraph9.drop 26).take 2 = ["חנינא", "לפי"]) else
  false

theorem textualCase (virgins widows levirate : Nat) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 5).take 6 = ["לא", "בתולות", "ולא", "אלמנות", "ולא", "מייבמין"]) ∧
    (virgins = 1 → widows = 1 → levirate = 1 → virgins + widows + levirate = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 72).take 5 = ["לפי", "שאין", "מערבין", "שמחה", "בשמחה"] ∧
     (words.drop 82).take 7 = ["מפני", "שמניח", "שמחת", "הרגל", "ועוסק", "בשמחת", "אשתו"]) ∧
    (reason «shmuel-(amora)» = 1 ∧ reason «rabbi-oshaya» = 1 ∧ reason «rabbah-b-rav-huna» = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoJoyMixedWithJoy
