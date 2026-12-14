import VerifiedTalmud.Catalog
/-! 28a:8–10. Leaven water with olive oil and salt, or goose fat on a goose feather. Abaye says none of these cured him until an Arab told him of unripe olive pits. Rabba bar bar Ḥana reports Rabbi Yoḥanan’s own rule against it; the Gemara answers that an important person is different. -/
namespace Talmud.RemediesForTheGums
open Catalog

def paragraph8 : List String := ["מאי", "סימניה", "רמי", "מידי", "בי", "ככי", "ומייתי", "דמא", "מבי", "דרי", "ממאי", "הוי", "מקרירי", "קרירי", "דחיטי", "ומחמימי", "חמימי", "דשערי", "ומשיורי", "כסא", "דהרסנא", "מאי", "עבדא", "ליה", "א\"ר", "אחא", "בריה", "דרבא", "מי", "שאור", "ושמן", "זית", "ומלח", "ומר", "בר", "רב", "אשי", "אמר", "משחא", "דאווזא", "בגדפא", "דאווזא"]
def paragraph9 : List String := ["אמר", "אביי", "אנא", "עבדי", "כולהו", "ולא", "איתסאי", "עד", "דאמר", "לי", "ההוא", "טייעא", "אייתי", "קשייתא", "דזיתא", "דלא", "מלו", "תילתא", "וקלנהו", "אמרא", "חדתא", "ודביק", "ביה", "דדרי", "עבדי", "הכי", "ואיתסאי"]
def paragraph10 : List String := ["ורבי", "יוחנן", "היכי", "עביד", "הכי", "והאמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "כל", "מכה", "שמחללין", "עליה", "את", "השבת", "אין", "מתרפאין", "מהן", "אדם", "חשוב", "שאני"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev remedyOf (p : Person) : Option String := if p = «rav-aha-b-rava» then some "מי שאור ושמן זית ומלח" else if p = «mar-b-rav-ashi» then some "משחא דאווזא" else none
abbrev mayBeTreated (shabbatGradeWound importantPerson : Bool) := !shabbatGradeWound || importantPerson

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 25).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 33).take 4 = ["ומר", "בר", "רב", "אשי"]) else
  if p = «abaye» then decide ((words.drop 42).take 3 = ["אמר", "אביי", "אנא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 69).take 3 = ["ורבי", "יוחנן", "היכי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 75).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 28).take 5 = ["מי", "שאור", "ושמן", "זית", "ומלח"] ∧
     (words.drop 38).take 4 = ["משחא", "דאווזא", "בגדפא", "דאווזא"]) ∧
    (remedyOf «rav-aha-b-rava» = some "מי שאור ושמן זית ומלח" ∧ remedyOf «mar-b-rav-ashi» = some "משחא דאווזא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 82).take 12 = ["כל", "מכה", "שמחללין", "עליה", "את", "השבת", "אין", "מתרפאין", "מהן", "אדם", "חשוב", "שאני"]) ∧
    (mayBeTreated true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RemediesForTheGums
