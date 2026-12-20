import VerifiedTalmud.Catalog
/-! 32a:33. Read the fast cue as Rava’s rule and the lock as the closing of the gates. Charity identifies the earlier comparison involving fasting. The middle pair after the priest therefore reverses the order of the paragraphs. Beginning with Rabbi Elazar on prayer and deeds at the top of the next page, use the indicated cue-to-paragraph assignment. Reordering by the same transposition recovers source order without losses. -/
namespace Talmud.SevenCuesAcrossThePage
open Catalog

def words : List String := ["(סימן", "מעשי\"ם", "צדק\"ה", "קרב\"ן", "כה\"ן", "תעני\"ת", "מנע\"ל", "ברז\"ל):"]
def context32bp1 : List String := ["אמר", "ר'", "אלעזר", "גדולה", "תפלה", "יותר", "ממעשים", "טובים", "שאין", "לך", "גדול", "במעשים", "טובים", "יותר", "ממשה", "רבינו", "אעפ\"כ", "לא", "נענה", "אלא", "בתפלה", "שנאמר", "(דברים", "ג,", "כו)", "אל", "תוסף", "דבר", "אלי", "וסמיך", "ליה", "עלה", "ראש", "הפסגה:"]
def context32bp2 : List String := ["וא\"ר", "אלעזר", "גדולה", "תענית", "יותר", "מן", "הצדקה", "מאי", "טעמא", "זה", "בגופו", "וזה", "בממונו:"]
def context32bp3 : List String := ["וא\"ר", "אלעזר", "גדולה", "תפלה", "יותר", "מן", "הקרבנות", "שנא'", "(ישעיהו", "א,", "יא)", "למה", "לי", "רוב", "זבחיכם", "וכתיב", "ובפרשכם", "כפיכם"]
def context32bp4 : List String := ["א\"ר", "יוחנן", "כל", "כהן", "שהרג", "את", "הנפש", "לא", "ישא", "את", "כפיו", "שנא'", "(ישעיהו", "א,", "טו)", "ידיכם", "דמים", "מלאו:"]
def context32bp5 : List String := ["וא\"ר", "אלעזר", "מיום", "שחרב", "בית", "המקדש", "ננעלו", "שערי", "תפלה", "שנאמר", "(איכה", "ג,", "ח)", "גם", "כי", "אזעק", "ואשוע", "שתם", "תפלתי", "ואע\"פ", "ששערי", "תפלה", "ננעלו", "שערי", "דמעה", "לא", "ננעלו", "שנאמר", "(תהלים", "לט,", "יג)", "שמעה", "תפלתי", "ה'", "ושועתי", "האזינה", "אל", "דמעתי", "אל", "תחרש"]
def context32bp6 : List String := ["רבא", "לא", "גזר", "תעניתא", "ביומא", "דעיבא", "משום", "שנא'", "(איכה", "ג,", "מד)", "סכותה", "בענן", "לך", "מעבור", "תפלה:"]
def context32bp7 : List String := ["וא\"ר", "אלעזר", "מיום", "שחרב", "בית", "המקדש", "נפסקה", "חומת", "ברזל", "בין", "ישראל", "לאביהם", "שבשמים", "שנא'", "(יחזקאל", "ד,", "ג)", "ואתה", "קח", "לך", "מחבת", "ברזל", "ונתתה", "אותה", "קיר", "ברזל", "בינך", "ובין", "העיר:"]


inductive Cue where
  | deeds | charity | offering | priest | fast | lock | iron
  deriving DecidableEq
open Cue
def sequence := [deeds, charity, offering, priest, fast, lock, iron]
def targets := [1, 2, 3, 4, 6, 5, 7]
def lookup (n : Nat) := targets[n]?

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context32bp1.drop 2).take 1 = ["אלעזר"]) else
  false

theorem inversion :
    ((context32bp2.drop 2).take 5 = ["גדולה", "תענית", "יותר", "מן", "הצדקה"] ∧
     (context32bp3.drop 2).take 5 = ["גדולה", "תפלה", "יותר", "מן", "הקרבנות"] ∧
     (context32bp4.drop 2).take 5 = ["כל", "כהן", "שהרג", "את", "הנפש"] ∧
     (context32bp5.drop 6).take 3 = ["ננעלו", "שערי", "תפלה"] ∧
     (context32bp6.drop 1).take 3 = ["לא", "גזר", "תעניתא"] ∧
     (context32bp7.drop 7).take 2 = ["חומת", "ברזל"] ∧
     (words.drop 4).take 4 = ["כה\"ן", "תעני\"ת", "מנע\"ל", "ברז\"ל):"]) ∧
    ((List.range 7).filter (fun i => lookup i != some (i+1)) = [4,5] ∧ sequence[4]? = some fast ∧ sequence[5]? = some lock) := by
  refine ⟨by decide, ?_⟩
  decide

theorem alignment :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (context32bp2.drop 2).take 5 = ["גדולה", "תענית", "יותר", "מן", "הצדקה"] ∧
     (context32bp3.drop 2).take 5 = ["גדולה", "תפלה", "יותר", "מן", "הקרבנות"] ∧
     (context32bp4.drop 2).take 5 = ["כל", "כהן", "שהרג", "את", "הנפש"] ∧
     (context32bp5.drop 6).take 3 = ["ננעלו", "שערי", "תפלה"] ∧
     (context32bp6.drop 1).take 3 = ["לא", "גזר", "תעניתא"] ∧
     (context32bp7.drop 7).take 2 = ["חומת", "ברזל"] ∧
     (words.drop 0).take 4 = ["(סימן", "מעשי\"ם", "צדק\"ה", "קרב\"ן"]) ∧
    (sequence.Nodup ∧ targets.Nodup ∧ targets.map (fun n => lookup (n-1)) = (List.range 7).map (fun i => some (i+1))) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenCuesAcrossThePage
