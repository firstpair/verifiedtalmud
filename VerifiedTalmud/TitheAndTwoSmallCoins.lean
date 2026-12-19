import VerifiedTalmud.Catalog
/-! 53a:5–6, 53a:7–8, 53a:9. In the challenge to Ḥizkiya, mixed legal levels block one combination. Even matching rabbinic status is insufficient when demai might be replaced by definite tithe. Count whole coins affected in this proposed redemption. One half remains without engaging the second coin, explaining the concern about substituting small coins for the issar. For eligible tithe, Rabbi Elazar permits redemption of impure produce even within Jerusalem. This is one step of the challenge. -/
namespace Talmud.TitheAndTwoSmallCoins
open Catalog

def paragraph5 : List String := ["וניתי", "מעשר", "דאית", "ליה", "ונצטרפינהו", "דאורייתא", "ודרבנן", "לא", "מצטרפי"]
def paragraph6 : List String := ["וניתי", "דמאי", "דלמא", "אתי", "לאתויי", "ודאי"]
def paragraph7 : List String := ["וניתי", "שתי", "פרוטות", "ונחלל", "עלייהו", "מעשר", "בפרוטה", "ומחצה", "ונחלל", "האי", "על", "היאך", "יתירא", "מי", "סברת", "פרוטה", "ומחצה", "תפסה", "שתי", "פרוטות", "לא", "פרוטה", "תפסה", "פרוטה", "וחצי", "פרוטה", "לא", "תפסה", "הדר", "הויא", "ליה", "דאוריית'", "ודרבנן", "ודאורייתא", "ודרבנן", "לא", "מצטרפי"]
def paragraph8 : List String := ["ונייתי", "איסר", "דלמא", "אתי", "לאתויי", "פרוטות"]
def paragraph9 : List String := ["ושנכנס", "לירושלים", "ויצא", "ואמאי", "וליהדר", "ונעייליה", "בשנטמא", "ונפרקיה", "דאמר", "ר'", "אלעזר", "מנין", "למעשר", "שני", "שנטמא", "שפודין", "אותו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context53ap4 : List String := ["לא", "סלקא", "דעתך", "דתניא", "בהדיא", "מעשר", "שני", "בטיל", "ברובא", "ובאיזה", "מעשר", "שני", "אמרו", "במעשר", "שאין", "בו", "שוה", "פרוטה", "ושנכנס", "לירושלים", "ויצא", "ואם", "איתא", "לדחזקיה", "ליעבד", "ליה", "לדחזקיה", "וניחל", "ליה", "על", "מעות", "הראשונות", "דלא", "פריק"]
def context53ap9 : List String := ["ושנכנס", "לירושלים", "ויצא", "ואמאי", "וליהדר", "ונעייליה", "בשנטמא", "ונפרקיה", "דאמר", "ר'", "אלעזר", "מנין", "למעשר", "שני", "שנטמא", "שפודין", "אותו"]
def context53bp1 : List String := ["אפילו", "בירושלים", "שנא'", "(דברים", "יד,", "כד)", "כי", "לא", "תוכל", "שאתו", "ואין", "שאת", "אלא", "אכילה", "שנאמר", "(בראשית", "מג,", "לד)", "וישא", "משאת", "מאת", "פניו"]
def combine (torahA torahB confusion : Bool) := (torahA == torahB) && !confusion
def seized (halves : Nat) := halves / 2
def redeem (inside impure : Bool) := !inside || impure
def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((context53ap4.drop 21).take 3 = ["ואם", "איתא", "לדחזקיה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context53ap9.drop 8).take 3 = ["דאמר", "ר'", "אלעזר"]) else
  false

theorem otherTithe  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 5).take 4 = ["דאורייתא", "ודרבנן", "לא", "מצטרפי"] ∧
     (words.drop 11).take 4 = ["דלמא", "אתי", "לאתויי", "ודאי"]) ∧
    (combine false true false = false ∧ combine false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoCoins  :
    ((words.drop 35).take 8 = ["לא", "פרוטה", "תפסה", "פרוטה", "וחצי", "פרוטה", "לא", "תפסה"] ∧
     (words.drop 54).take 4 = ["דלמא", "אתי", "לאתויי", "פרוטות"]) ∧
    (seized 3 = 1 ∧ 3 - 2 * seized 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem jerusalem  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 69).take 6 = ["מנין", "למעשר", "שני", "שנטמא", "שפודין", "אותו"]) ∧
    (((context53bp1.drop 0).take 2 = ["אפילו", "בירושלים"]) ∧ (redeem true true = true ∧ redeem true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TitheAndTwoSmallCoins
