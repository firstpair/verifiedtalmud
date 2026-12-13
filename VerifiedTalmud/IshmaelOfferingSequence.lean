import VerifiedTalmud.Catalog
/-! 59a:16–18. Assume the sin offering precedes the accompanying burnt offering. Rabbi Yishmael’s three requirements then reduce to checking the two remaining times. Assume strictly ordered times. The offering types do not relax the precedence constraint. -/
namespace Talmud.IshmaelOfferingSequence
open Catalog

def paragraph16 : List String := ["והאיכא", "עולה", "וכ\"ת", "עולה", "לא", "מעכבא", "והתניא", "ר'", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "כשם", "שחטאתו", "ואשמו", "מעכבין", "אותו", "כך", "עולתו", "מעכבתו"]
def paragraph17 : List String := ["וכי", "תימא", "בשקרבה", "עולתו", "ומי", "קרבה", "עולתו", "קודם", "לחטאתו", "ראשון", "והתניא", "(ויקרא", "ה,", "ח)", "והקריב", "את", "אשר", "לחטאת", "ראשונה", "מה", "תלמוד", "לומר", "אם", "ללמד", "שתהא", "קודמת", "לעולה", "הרי", "כבר", "נאמר", "(ויקרא", "ה,", "י)", "ואת", "השני", "יעשה", "עולה", "כמשפט"]
def paragraph18 : List String := ["אלא", "זה", "בנה", "אב", "לכל", "חטאות", "שיהו", "קודמות", "לכל", "עולות", "הבאות", "עמהן", "וקי\"ל", "דאפילו", "חטאת", "העוף", "קודמת", "לעולת", "בהמה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
def completed (sin guilt burnt time : Nat) := sin ≤ time ∧ guilt ≤ time ∧ burnt ≤ time

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 8).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (s g b t : Nat) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 16).take 8 = ["כשם", "שחטאתו", "ואשמו", "מעכבין", "אותו", "כך", "עולתו", "מעכבתו"] ∧
     (words.drop 66).take 6 = ["לכל", "חטאות", "שיהו", "קודמות", "לכל", "עולות"]) ∧
    (s < b → (completed s g b t ↔ max g b ≤ t)) := by
  refine ⟨by decide, ?_⟩
  unfold completed
  omega

theorem consequence (s g b : Nat) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 42).take 1 = ["ראשונה"] ∧
     (words.drop 57).take 5 = ["ואת", "השני", "יעשה", "עולה", "כמשפט"] ∧
     (words.drop 76).take 5 = ["חטאת", "העוף", "קודמת", "לעולת", "בהמה"]) ∧
    (s < b → ¬ completed s g b s) := by
  refine ⟨by decide, ?_⟩
  unfold completed
  omega

end Talmud.IshmaelOfferingSequence
