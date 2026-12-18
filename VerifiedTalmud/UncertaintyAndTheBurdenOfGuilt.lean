import VerifiedTalmud.Catalog
/-! 23a:5. The verse couples lack of knowledge with a burden. Issi ben Yehuda repeats it at 23a:7. The flags mark uncertainty and bearing guilt in the same case. In Issi’s argument at 23a:7 the two flags now record a burden in the uncertain and deliberate cases respectively. Model only the direction of his inference. -/
namespace Talmud.UncertaintyAndTheBurdenOfGuilt
open Catalog

def words : List String := ["כיוצא", "בדבר", "אתה", "אומר", "(ויקרא", "ה,", "יז)", "ולא", "ידע", "ואשם", "ונשא", "עונו"]

def context23ap7 : List String := ["איסי", "בן", "יהודה", "אומר", "ולא", "ידע", "ואשם", "ונשא", "עונו", "ומה", "מי", "שנתכוון", "לעלות", "בידו", "בשר", "טלה", "ועלה", "בידו", "בשר", "חזיר", "כגון", "שתי", "חתיכות", "אחת", "של", "חלב", "ואחת", "של", "שומן", "ונשא", "עונו", "המתכוון", "לעלות", "בידו", "בשר", "חזיר", "ועלה", "בידו", "בשר", "חזיר", "על", "אחת", "כמה", "וכמה"]
abbrev ruledOut2070 (uncertain burden : Bool) := uncertain && burden
abbrev stronger2070 (uncertain deliberate : Bool) := !uncertain || deliberate
def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((context23ap7.drop 0).take 3 = ["איסי", "בן", "יהודה"]) else
  false

theorem textualCase (u b : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 7).take 5 = ["ולא", "ידע", "ואשם", "ונשא", "עונו"]) ∧
    (ruledOut2070 u b = true ↔ ¬ (b = true → u = false)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases b <;> decide

theorem consequence (u d : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 9).take 3 = ["ואשם", "ונשא", "עונו"]) ∧
    (stronger2070 u d = false ↔ u = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases d <;> decide

end Talmud.UncertaintyAndTheBurdenOfGuilt
