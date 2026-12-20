import VerifiedTalmud.Catalog
/-! 5a:1–3, 5a:4, 5a:5–6, 5a:7, 5a:11. For those seeking a proof independent of the school of Rabbi Yishmael, assume the required entire shave and an otherwise applicable prohibition. Its reach to this act depends on whether full removal counts. For this proposed analogy treat restricted application as a possible defeater even if the source conflict is established. Model the proposed transfer as using a second instruction only after the narrower class is covered and the instruction has no other independent use. A separate doubt about priests with extra duties can consume the second instruction even after the first example. Allow release from the nazirite vow to defeat that analogy. An independent argument from the wording for fringes can then matter precisely when available. The next objection tests that availability. -/
namespace Talmud.ShavingAndTheLimitsOfAnalogy
open Catalog

def paragraph1 : List String := ["תינח", "לתנא", "דבי", "ר'", "ישמעאל", "לרבנן", "מנא", "להו"]
def paragraph2 : List String := ["נפקא", "להו", "מראשו", "דתניא", "(ויקרא", "יד,", "ט)", "ראשו", "מה", "תלמוד", "לומר", "לפי", "שנאמר", "(ויקרא", "יט,", "כז)", "לא", "תקיפו", "(את)", "פאת", "ראשכם", "שומע", "אני", "אף", "מצורע", "כן"]
def paragraph3 : List String := ["תלמוד", "לומר", "ראשו", "וקא", "סבר", "האי", "תנא", "הקפת", "כל", "הראש", "שמה", "הקפה"]
def paragraph4 : List String := ["איכא", "למיפרך", "מה", "ללאו", "דהקפה", "שכן", "לאו", "שאין", "שוה", "בכל"]
def paragraph5 : List String := ["אלא", "אתיא", "מזקנו", "דתניא", "(ויקרא", "יד,", "ט)", "זקנו", "מה", "תלמוד", "לומר", "לפי", "שנאמר", "(ויקרא", "כא,", "ה)", "ופאת", "זקנם", "לא", "יגלחו", "שומע", "אני", "אף", "כהן", "מצורע", "כן", "ת\"ל", "זקנו"]
def paragraph6 : List String := ["ואם", "אינו", "ענין", "ללאו", "שאין", "שוה", "בכל", "תנהו", "ענין", "ללאו", "השוה", "בכל"]
def paragraph7 : List String := ["ואכתי", "איצטריך", "סד\"א", "שאני", "כהנים", "הואיל", "וריבה", "בהן", "הכתוב", "מצות", "יתירות", "אפילו", "לאו", "שאין", "שוה", "בכל", "לא", "דחי", "קמ\"ל", "דדחי"]
def paragraph11 : List String := ["אלא", "לעולם"]
def context5ap10 : List String := ["ליגמר", "מנזיר", "אלא", "מנזיר", "מ\"ט", "לא", "גמרינן", "דאיכא", "למיפרך", "שכן", "ישנו", "בשאלה", "ה\"נ", "איכא", "למיפרך", "שכן", "ישנו", "בשאלה"]
def context5bp1 : List String := ["מקרא", "קמא", "אם", "כן", "לימא", "קרא", "ציצית", "תעשה", "לך", "גדילים", "למה", "לי", "ש\"מ", "לאפנויי"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph11

def generalize (conflict limited independentNeed : Bool) :=
  conflict && !limited && !independentNeed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 1 = ["ישמעאל"]) else
  false

theorem wholeHead (required counts : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 5 = ["תינח", "לתנא", "דבי", "ר'", "ישמעאל"] ∧
     (words.drop 24).take 5 = ["לא", "תקיפו", "(את)", "פאת", "ראשכם"] ∧
     (words.drop 41).take 5 = ["הקפת", "כל", "הראש", "שמה", "הקפה"]) ∧
    ((required && counts) ≠ required ↔ required = true ∧ counts = false) := by
  refine ⟨by decide, ?_⟩
  cases required <;> cases counts <;> decide

theorem unequalReach (c : Bool) :
    ((words.drop 51).take 5 = ["שכן", "לאו", "שאין", "שוה", "בכל"]) ∧
    (generalize c true false ≠ c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem aSecondWord (covered needed : Bool) :
    ((words.drop 82).take 2 = ["ת\"ל", "זקנו"] ∧
     (words.drop 91).take 5 = ["תנהו", "ענין", "ללאו", "השוה", "בכל"]) ∧
    ((covered && !needed) = true ↔ covered = true ∧ needed = false) := by
  refine ⟨by decide, ?_⟩
  cases covered <;> cases needed <;> decide

theorem priestlyDuties (priestlyDoubt : Bool) :
    ((words.drop 101).take 6 = ["הואיל", "וריבה", "בהן", "הכתוב", "מצות", "יתירות"]) ∧
    (generalize true false priestlyDoubt = false ↔ priestlyDoubt = true) := by
  refine ⟨by decide, ?_⟩
  cases priestlyDoubt <;> decide

theorem backToFringes (fringe : Bool) :
    ((context5ap10.drop 9).take 3 = ["שכן", "ישנו", "בשאלה"] ∧
     (context5bp1.drop 0).take 2 = ["מקרא", "קמא"] ∧
     (context5bp1.drop 9).take 3 = ["גדילים", "למה", "לי"] ∧
     (words.drop 116).take 2 = ["אלא", "לעולם"]) ∧
    ((generalize true true false || fringe) = true ↔ fringe = true) := by
  refine ⟨by decide, ?_⟩
  cases fringe <;> decide

end Talmud.ShavingAndTheLimitsOfAnalogy
