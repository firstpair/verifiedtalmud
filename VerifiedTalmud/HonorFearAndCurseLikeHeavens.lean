import VerifiedTalmud.Catalog
/-! 30b:18–20. Acts 0, 1 and 2 are honor, fear and cursing, act 3 is striking; the flag marks that a verse about parents and a verse about God use the same term. For honor both verses say “honor”, so the two are equated. Striking is act 3. Whatever verses one finds, it cannot be said of God, so the equation never holds for it. -/
namespace Talmud.HonorFearAndCurseLikeHeavens
open Catalog

def paragraph18 : List String := ["ת\"ר", "נאמר", "(שמות", "כ,", "יב)", "כבד", "את", "אביך", "ואת", "אמך", "ונאמר", "(משלי", "ג,", "ט)", "כבד", "את", "ה'", "מהונך", "השוה", "הכתוב", "כבוד", "אב", "ואם", "לכבוד", "המקום"]
def paragraph19 : List String := ["נאמר", "(ויקרא", "יט,", "ג)", "איש", "אמו", "ואביו", "תיראו", "ונאמר", "(דברים", "ו,", "יג)", "את", "ה'", "אלהיך", "תירא", "ואותו", "תעבוד", "השוה", "הכתוב", "מוראת", "אב", "ואם", "למוראת", "המקום"]
def paragraph20 : List String := ["נאמר", "(שמות", "כא,", "יז)", "מקלל", "אביו", "ואמו", "מות", "יומת", "ונאמר", "(ויקרא", "כד,", "טו)", "איש", "איש", "כי", "יקלל", "אלהיו", "ונשא", "חטאו", "השוה", "הכתוב", "ברכת", "אב", "ואם", "לברכת", "המקום", "אבל", "בהכאה", "ודאי", "אי", "אפשר"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev equatedWithGod (act : Nat) (bothVerses : Bool) : Bool := decide (act ≤ 2) && bothVerses

theorem textualCase (v : Bool) :
    ((words.drop 18).take 7 = ["השוה", "הכתוב", "כבוד", "אב", "ואם", "לכבוד", "המקום"]) ∧
    (equatedWithGod 0 v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 77).take 5 = ["אבל", "בהכאה", "ודאי", "אי", "אפשר"]) ∧
    (equatedWithGod 3 v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.HonorFearAndCurseLikeHeavens
