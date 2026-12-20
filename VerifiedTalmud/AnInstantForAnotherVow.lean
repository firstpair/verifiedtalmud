import VerifiedTalmud.Catalog
/-! 75b:1, 75b:3. In Rabbi Eliezer’s anticipatory annulment case let another undertaking attach at the first viable instant. When there is no such attempt this particular test cannot distinguish the mechanisms. Test the rejected inference from tense. An assertion only about the past is compatible with either future, whatever a later independent proof may show. -/
namespace Talmud.AnInstantForAnotherVow
open Catalog

def paragraph1 : List String := ["כגון", "דאתפיס", "אחרינא", "בהדין", "נדרא", "אי", "אמרת", "חלין", "הויא", "תפיסותא", "אי", "אמרת", "לא", "חלין", "לא", "איכא", "מששא"]
def paragraph3 : List String := ["מי", "קתני", "שאינן", "באין", "שלא", "באו", "קתני", "עדיין", "לא", "באו"]
def context75bp2 : List String := ["מאי", "ת\"ש", "אמר", "רבי", "אליעזר", "אם", "הפר", "נדרים", "שבאו", "לכלל", "איסור", "לא", "יפר", "נדרים", "שלא", "באו", "לכלל", "איסור", "שמע", "מינה", "לא", "חלין"]
def context75ap7 : List String := ["גמ׳", "איבעיא", "להו", "לר\"א", "מיחל", "חלין", "ובטלין", "או", "דלמא", "לא", "חלין", "כלל", "למאי", "נפקא", "מינה"]
def context76ap3 : List String := ["ת\"ש", "אמר", "להם", "ר\"א", "ומה", "זרעים", "טמאים", "כיון", "שזרען", "בקרקע", "טהורין", "זרועין", "ועומדים", "לא", "כל", "שכן", "ש\"מ", "לא", "חיילין"]
def words : List String := paragraph1 ++ paragraph3

def available (takesEffect dependent : Bool) := takesEffect && dependent
def hasNotYet (past _futureAct : Bool) := !past

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context75bp2.drop 2).take 3 = ["אמר", "רבי", "אליעזר"]) else
  false

theorem instant (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context75ap7.drop 4).take 8 = ["מיחל", "חלין", "ובטלין", "או", "דלמא", "לא", "חלין", "כלל"] ∧
     (words.drop 0).take 5 = ["כגון", "דאתפיס", "אחרינא", "בהדין", "נדרא"]) ∧
    (available true d ≠ available false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem yet (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context76ap3.drop 16).take 3 = ["ש\"מ", "לא", "חיילין"] ∧
     (words.drop 17).take 10 = ["מי", "קתני", "שאינן", "באין", "שלא", "באו", "קתני", "עדיין", "לא", "באו"]) ∧
    (hasNotYet p true = hasNotYet p false ∧ (hasNotYet p true = true ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AnInstantForAnotherVow
