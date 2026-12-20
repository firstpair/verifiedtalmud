import VerifiedTalmud.Catalog
/-! 24b:13. In Rabbi Shimon’s reading for collection, require priestly vestments. Without a finger clause the hand variable has no effect. Introduce the finger clause while keeping the clothing test in both cases. The ensuing objection about application warns against assuming this model for every act. -/
namespace Talmud.PriesthoodAndTheRightHand
open Catalog

def words : List String := ["ואלא", "כהן", "למה", "לי", "בכיהונן"]
def context24bp11 : List String := ["מי", "בעי", "ר\"ש", "תרתי", "והתניא", "רבי", "שמעון", "אומר", "כל", "מקום", "שנאמר", "יד", "אינו", "אלא", "ימין", "אצבע", "אינו", "אלא", "ימין"]
def context24bp12 : List String := ["אצבע", "לא", "בעיא", "כהונה", "כהונה", "בעיא", "אצבע"]
def context24bp14 : List String := ["והרי", "זריקה", "דלא", "כתב", "בהו", "אלא", "כהונה", "ותנן", "זרק", "בשמאל", "פסול", "ולא", "פליג", "רבי", "שמעון"]


def collection (finger right clothed : Bool) := (!finger || right) && clothed

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context24bp11.drop 5).take 2 = ["רבי", "שמעון"]) else
  false

theorem priestlyState (r c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context24bp12.drop 0).take 7 = ["אצבע", "לא", "בעיא", "כהונה", "כהונה", "בעיא", "אצבע"] ∧
     (words.drop 0).take 4 = ["ואלא", "כהן", "למה", "לי"] ∧
     (words.drop 4).take 1 = ["בכיהונן"]) ∧
    (collection false r c = c ∧ collection false true c = collection false false c) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem independentTest (r c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context24bp14.drop 0).take 2 = ["והרי", "זריקה"] ∧
     (words.drop 1).take 4 = ["כהן", "למה", "לי", "בכיהונן"]) ∧
    (collection true r c ≠ collection false r c ↔ c = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.PriesthoodAndTheRightHand
