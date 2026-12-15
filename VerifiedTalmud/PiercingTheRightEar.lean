import VerifiedTalmud.Catalog
/-! 15a:1–3. Rabbi Eliezer of the baraita, the Tanna Rabbi Eliezer ben Hyrcanus; the Gemara’s “other Sage” is called Rabbi Elazar in the English. Anyone the model marks as teaching it is Rabbi Eliezer. His ear, not hers: only a male slave, on the right ear; the flags mark a male and the right ear. -/
namespace Talmud.PiercingTheRightEar
open Catalog

def paragraph1 : List String := ["ואידך", "ההיא", "לגזירה", "שוה", "הוא", "דאתא", "דתניא", "רבי", "אליעזר", "אומר", "מנין", "לרציעה", "שהיא", "באזן", "ימנית", "נאמר", "כאן", "אזן", "ונאמר", "להלן", "(ויקרא", "יד,", "יד)", "אזן", "מה", "להלן", "ימין", "אף", "כאן", "ימין"]
def paragraph2 : List String := ["ואידך", "א\"כ", "לימא", "קרא", "אזן", "מאי", "אזנו"]
def paragraph3 : List String := ["ואידך", "ההוא", "מיבעי", "ליה", "אזנו", "ולא", "אזנה", "ואידך", "נפקא", "לה", "(שמות", "כא,", "ה)", "מואם", "יאמר", "העבד", "העבד", "ולא", "אמה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev pierced (male rightEar : Bool) : Bool := male && rightEar
abbrev teaches (p : Person) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 5 = ["מנין", "לרציעה", "שהיא", "באזן", "ימנית"]) ∧
    (∀ p : Person, teaches p = true → p = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (r m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 41).take 3 = ["אזנו", "ולא", "אזנה"]) ∧
    (pierced true true = true ∧ pierced false r = false ∧ pierced m false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

end Talmud.PiercingTheRightEar
