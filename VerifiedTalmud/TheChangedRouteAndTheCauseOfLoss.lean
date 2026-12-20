import VerifiedTalmud.Catalog
/-! 78a:5, 78a:6, 78a:7. Assume a change between mountain and valley. Slipping is charged on the mountain. Overheating is charged in the valley and also when caused by an ascent. The ascent flag matters only for heat on the mountain. Keep this obligation of the owner separate from the renter’s liability for changing terrain. Compare the four cases as the mishna initially presents them. The school of Rabbi Yannai, Rabbi Yosei bar Ḥanina and Rabba supply particular hazards. Rabbi Ḥiyya bar Abba transmits Rabbi Yoḥanan’s alternative appeal to Rabbi Meir on unauthorized use. For a changed route compare liability for deviation alone with the causal test. -/
namespace Talmud.TheChangedRouteAndTheCauseOfLoss
open Catalog

def paragraph5 : List String := ["מתני׳", "השוכר", "את", "החמור", "להוליכו", "בהר", "והוליכו", "בבקעה", "בבקע'", "והוליכו", "בהר", "אפילו", "זו", "עשר", "מילין", "וזו", "עשר", "מילין", "ומתה", "חייב", "השוכר", "את", "החמור", "להוליכה", "בהר", "והוליכה", "בבקעה", "אם", "החליקה", "פטור", "ואם", "הוחמה", "חייב", "להוליכה", "בבקעה", "והוליכה", "בהר", "אם", "החליקה", "חייב", "ואם", "הוחמה", "פטור", "אם", "מחמת", "המעלה", "חייב"]
def paragraph6 : List String := ["השוכר", "את", "החמור", "והבריקה", "או", "שנעשית", "אנגריא", "אומר", "לו", "הרי", "שלך", "לפניך", "מתה", "או", "נשברה", "חייב", "להעמיד", "[לו]", "חמור:"]
def paragraph7 : List String := ["גמ׳", "מ\"ש", "רישא", "דלא", "קא", "מפליג", "ומאי", "שנא", "סיפא", "דקא", "מפליג"]
def context78ap8 : List String := ["אמרי", "דבי", "ר'", "ינאי", "רישא", "שמתה", "מחמת", "אויר", "דאמרינן", "אוירא", "דהר", "קטלה", "ואמרינן", "אוירא", "דבקעה", "קטלה", "ר'", "יוסי", "בר", "חנינא", "אמר", "כגון", "שמתה", "מחמת", "אובצנא", "רבה", "אמר", "כגון", "שהכישה", "נחש"]
def context78ap9 : List String := ["רבי", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "הא", "מני", "ר\"מ", "היא", "דאמר", "כל", "המעביר", "על", "דעת", "של", "בעל", "הבית"]
def context78bp1 : List String := ["נקרא", "גזלן"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7

inductive Event where
  | ill | requisitioned | dead | broken
  deriving DecidableEq
def due (actualMountain slipped climb : Bool) :=
  if slipped then actualMountain else !actualMountain || climb
def replace : Event → Bool
  | .dead | .broken => true
  | _ => false
def strict (change relevant : Bool) := change || relevant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((context78ap8.drop 1).take 3 = ["דבי", "ר'", "ינאי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context78ap8.drop 17).take 3 = ["יוסי", "בר", "חנינא"]) else
  if p = «rabbah-b-nachmani» then decide ((context78ap8.drop 25).take 2 = ["רבה", "אמר"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((context78ap9.drop 0).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context78ap9.drop 4).take 3 = ["אמר", "ר'", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((context78ap9.drop 9).take 2 = ["ר\"מ", "היא"]) else
  false

theorem terrain (hill slip climb : Bool) :
    ((words.drop 5).take 3 = ["בהר", "והוליכו", "בבקעה"] ∧
     (words.drop 27).take 6 = ["אם", "החליקה", "פטור", "ואם", "הוחמה", "חייב"] ∧
     (words.drop 37).take 10 = ["אם", "החליקה", "חייב", "ואם", "הוחמה", "פטור", "אם", "מחמת", "המעלה", "חייב"]) ∧
    ((due hill slip true ≠ due hill slip false ↔ hill = true ∧ slip = false) ∧ due true true climb ≠ due false true climb) := by
  refine ⟨by decide, ?_⟩
  cases hill <;> cases slip <;> cases climb <;> decide

theorem substitute (e : Event) :
    ((words.drop 50).take 4 = ["והבריקה", "או", "שנעשית", "אנגריא"] ∧
     (words.drop 59).take 7 = ["מתה", "או", "נשברה", "חייב", "להעמיד", "[לו]", "חמור:"]) ∧
    (replace e = true ↔ e = .dead ∨ e = .broken) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem distinction (related : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context78bp1.drop 0).take 2 = ["נקרא", "גזלן"] ∧
     (words.drop 67).take 10 = ["מ\"ש", "רישא", "דלא", "קא", "מפליג", "ומאי", "שנא", "סיפא", "דקא", "מפליג"]) ∧
    (strict true related ≠ related ↔ related = false) := by
  refine ⟨by decide, ?_⟩
  cases related <;> decide

end Talmud.TheChangedRouteAndTheCauseOfLoss
