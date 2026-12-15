import VerifiedTalmud.Catalog
/-! 13a:7–9. They ate of the produce “on the morrow of the Passover” and not before, so the omer was brought first. Counting the Passover as 15 Nisan and its morrow as 16 is the modeling assumption. Rav Kahana (left unnamed, since the catalog does not yet distinguish the Rav Kahanas) answered: grain that did not reach a third of its growth in a gentile’s possession. Rabbi Yirmeya cites the exchange. Grain that reached a third with the gentile is unfit whatever grew afterwards. -/
namespace Talmud.OmerFromGrainBelowAThird
open Catalog

def paragraph7 : List String := ["הדר", "א\"ר", "ירמיה", "לאו", "מילתא", "היא", "דאמרי", "דבעו", "מיניה", "חברייא", "מרב", "כהנא", "עומר", "שהקריבו", "ישראל", "בכניסתן", "לארץ", "מהיכן", "הקריבוהו", "אם", "תאמר", "דעייל", "ביד", "נכרי", "(ויקרא", "כג,", "י)", "קצירכם", "אמר", "רחמנא", "ולא", "קציר", "נכרי"]
def paragraph8 : List String := ["ממאי", "דאקריבו", "דלמא", "לא", "אקריבו", "לא", "ס\"ד", "דכתיב", "(יהושע", "ה,", "יא)", "ויאכלו", "מעבור", "הארץ", "ממחרת", "הפסח", "ממחרת", "הפסח", "אכול", "מעיקרא", "לא", "אכול", "דאקריבו", "עומר", "והדר", "אכלי", "מהיכן", "הקריבו"]
def paragraph9 : List String := ["אמר", "להן", "כל", "שלא", "הביא", "שליש", "ביד", "נכרי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev fitForOmer (thirdWithGentile grewWithJew : Bool) : Bool := !thirdWithGentile && grewWithJew
abbrev ateAfterOmer (day : Nat) : Bool := decide (16 ≤ day)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["הדר", "א\"ר", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 49).take 6 = ["ממחרת", "הפסח", "אכול", "מעיקרא", "לא", "אכול"]) ∧
    (ateAfterOmer 16 = true ∧ ateAfterOmer 15 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 63).take 6 = ["כל", "שלא", "הביא", "שליש", "ביד", "נכרי"]) ∧
    (fitForOmer true j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.OmerFromGrainBelowAThird
