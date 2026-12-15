import VerifiedTalmud.Catalog
/-! 73a:1–3. Target 0 is pursuing a person to kill him, 1 a male, 2 a betrothed young woman; 3 an animal, 4 desecrating Shabbat, 5 idol worship. Only the first three. Harm is ranked: killing 2, blemishing a betrothed young woman 1. If the lesser harm permits saving her at his cost, all the more so the greater. -/
namespace Talmud.SavingThePursuedAtThePursuersCost
open Catalog

def paragraph1 : List String := ["מתני׳", "ואלו", "הן", "שמצילין", "אותן", "בנפשן", "הרודף", "אחר", "חבירו", "להרגו", "ואחר", "הזכר", "ואחר", "הנערה", "המאורסה", "אבל", "הרודף", "אחר", "בהמה", "והמחלל", "את", "השבת", "ועובד", "עבודת", "כוכבים", "אין", "מצילין", "אותן", "בנפשן:"]
def paragraph2 : List String := ["גמ׳", "ת\"ר", "מניין", "לרודף", "אחר", "חבירו", "להרגו", "שניתן", "להצילו", "בנפשו", "ת\"ל", "(ויקרא", "יט,", "טז)", "לא", "תעמוד", "על", "דם", "רעך", "והא", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדתניא", "מניין", "לרואה", "את", "חבירו", "שהוא", "טובע", "בנהר", "או", "חיה", "גוררתו", "או", "לסטין", "באין", "עליו", "שהוא", "חייב", "להצילו", "ת\"ל", "לא", "תעמוד", "על", "דם", "רעך", "אין", "ה\"נ"]
def paragraph3 : List String := ["ואלא", "ניתן", "להצילו", "בנפשו", "מנלן", "אתיא", "בקל", "וחומר", "מנערה", "המאורסה", "מה", "נערה", "המאורסה", "שלא", "בא", "אלא", "לפוגמה", "אמרה", "תורה", "ניתן", "להצילה", "בנפשו", "רודף", "אחר", "חבירו", "להרגו", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayStopWithLife (target : Nat) : Bool := target ≤ 2
abbrev harm (target : Nat) : Nat := if target == 0 then 2 else if target == 2 then 1 else 0

theorem textualCase  :
    ((words.drop 15).take 13 = ["אבל", "הרודף", "אחר", "בהמה", "והמחלל", "את", "השבת", "ועובד", "עבודת", "כוכבים", "אין", "מצילין", "אותן"]) ∧
    (mayStopWithLife 0 = true ∧ mayStopWithLife 2 = true ∧ mayStopWithLife 3 = false ∧ mayStopWithLife 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 91).take 7 = ["מה", "נערה", "המאורסה", "שלא", "בא", "אלא", "לפוגמה"]) ∧
    (harm 0 > harm 2 ∧ mayStopWithLife 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SavingThePursuedAtThePursuersCost
