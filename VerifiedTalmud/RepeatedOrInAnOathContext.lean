import VerifiedTalmud.Catalog
/-! 33b:10–11. Rabbi Eliezer at 33b:9 compares repeated occurrences of or. The challenge requires repetition in a nonmonetary context. The proposed counterexample lacks an oath. The reply narrows the comparison to the common setting of testimony and deposit oaths. -/
namespace Talmud.RepeatedOrInAnOathContext
open Catalog

def paragraph10 : List String := ["(במדבר", "לה,", "כא)", "אואין", "דרוצח", "יוכיחו", "שהן", "אואין", "ומדברים", "שלא", "בתביעת", "ממון"]
def paragraph11 : List String := ["דנין", "אואין", "שיש", "עמהן", "שבועה", "מאואין", "שיש", "עמהן", "שבועה", "ואל", "יוכיחו", "אואין", "דרוצח", "שאין", "עמהן", "שבועה"]

def words : List String := paragraph10 ++ paragraph11
def context33bp9 : List String := ["ת\"ר", "מנין", "שאין", "הכתוב", "מדבר", "אלא", "בתביעת", "ממון", "ר'", "אליעזר", "אומר", "נאמר", "כאן", "(ויקרא", "ה,", "א)", "אואין", "ונאמר", "להלן", "(ויקרא", "ה,", "כא)", "אואין", "מה", "להלן", "אינו", "מדבר", "אלא", "בתביעת", "ממון", "אף", "כאן", "אינו", "מדבר", "אלא", "בתביעת", "ממון"]
abbrev objection2022 (repeated oath monetary restrictOath : Bool) := repeated && !monetary && (!restrictOath || oath)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context33bp9.drop 8).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (r o m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 9 = ["אואין", "דרוצח", "יוכיחו", "שהן", "אואין", "ומדברים", "שלא", "בתביעת", "ממון"]) ∧
    (objection2022 r o m false = true ↔ r = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> cases m <;> decide

theorem consequence (r o m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 9 = ["דנין", "אואין", "שיש", "עמהן", "שבועה", "מאואין", "שיש", "עמהן", "שבועה"]) ∧
    (objection2022 r o m false ≠ objection2022 r o m true ↔ r = true ∧ o = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> cases m <;> decide

end Talmud.RepeatedOrInAnOathContext
