import VerifiedTalmud.Catalog
/-! 60a:8. Apply the mishna’s listed heads of damage in Rava’s discussion of the word field. Assume disjoint losses already valued. Even scorching the stones or the plowed earth can increase the total. Rava pairs the small loss of thorns with a larger loss of a stack. For positive amounts below any proposed higher minimum, the same additive model already records a charge. -/
namespace Talmud.AFieldBurnedByFire
open Catalog

def words : List String := ["מתני׳", "השולח", "את", "הבערה", "ואכלה", "עצים", "או", "אבנים", "או", "עפר", "חייב", "שנאמר", "(שמות", "כב,", "ה)", "כי", "תצא", "אש", "ומצאה", "קוצים", "ונאכל", "גדיש", "או", "הקמה", "או", "השדה", "שלם", "ישלם", "המבעיר", "את", "הבערה:"]
def context60ap9 : List String := ["גמ׳", "אמר", "רבא", "למה", "לי", "דכתב", "רחמנא", "קוצים", "גדיש", "קמה", "ושדה"]
def context60ap15 : List String := ["שדה", "למה", "לי", "לאתויי", "לחכה", "נירו", "וסכסכה", "אבניו", "ולכתוב", "רחמנא", "שדה", "ולא", "בעי", "הנך", "צריכא", "דאי", "כתב", "רחמנא", "שדה", "הוה", "אמינא", "מה", "שבשדה", "אין", "מידי", "אחרינא", "לא", "קמ\"ל"]
def context60ap10 : List String := ["צריכי", "דאי", "כתב", "רחמנא", "קוצים", "ה\"א", "קוצים", "הוא", "דחייב", "רחמנא", "משום", "דשכיח", "אש", "גבייהו", "ושכיח", "דפשע", "אבל", "גדיש", "דלא", "שכיח", "אש", "גבייהו", "ולא", "שכיח", "דפשע", "אימא", "לא", "ואי", "כתב", "רחמנא", "גדיש", "הוה", "אמינא", "גדיש", "חייב", "רחמנא", "משום", "דהפסד", "מרובה", "הוא", "אבל", "קוצים", "דהפסד", "מועט", "אימא", "לא"]


def assessment (wood stone soil : Nat) := wood + stone + soil
def narrow (wood _stone _soil : Nat) := wood

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context60ap9.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem extent (w s e : Nat) :
    (inPassage «rava» = true ∧
     (context60ap15.drop 3).take 5 = ["לאתויי", "לחכה", "נירו", "וסכסכה", "אבניו"] ∧
     (words.drop 1).take 10 = ["השולח", "את", "הבערה", "ואכלה", "עצים", "או", "אבנים", "או", "עפר", "חייב"]) ∧
    (assessment w s e - narrow w s e = s + e ∧ (narrow w s e < assessment w s e ↔ 0 < s ∨ 0 < e)) := by
  refine ⟨by decide, ?_⟩
  unfold assessment narrow
  omega

theorem small (small large : Nat) :
    (inPassage «rava» = true ∧
     (context60ap10.drop 40).take 6 = ["אבל", "קוצים", "דהפסד", "מועט", "אימא", "לא"] ∧
     (words.drop 18).take 8 = ["ומצאה", "קוצים", "ונאכל", "גדיש", "או", "הקמה", "או", "השדה"]) ∧
    (0 < small → small < large → 0 < assessment small 0 0 ∧ assessment small 0 0 < assessment large 0 0) := by
  refine ⟨by decide, ?_⟩
  simp [assessment] <;> omega

end Talmud.AFieldBurnedByFire
