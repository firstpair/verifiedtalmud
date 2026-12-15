import VerifiedTalmud.Catalog
/-! 57a:5–6. Represent the perimeter by corners and other points. True means included by the reading. Encode the precedent as selecting corners alone and transfer its coverage pointwise. -/
namespace Talmud.AllAroundAndTheCornersAnalogy
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "והא", "סביב", "כתיב"]
def paragraph6 : List String := ["מאי", "סביב", "סביב", "דקרנות", "דאי", "לא", "תימא", "הכי", "גבי", "עולה", "דכתיב", "(ויקרא", "א,", "ה)", "וזרקו", "(בני", "אהרן)", "את", "הדם", "על", "המזבח", "סביב", "ה\"נ", "סביב", "ממש", "אלא", "מאי", "סביב", "סביב", "דקרנות", "ה\"נ", "מאי", "סביב", "סביב", "דקרנות"]

def words : List String := paragraph5 ++ paragraph6
abbrev covered (literal corner : Bool) := literal || corner

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «aaron» then decide ((words.drop 24).take 1 = ["אהרן)"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 5).take 3 = ["והא", "סביב", "כתיב"] ∧
     (words.drop 8).take 4 = ["מאי", "סביב", "סביב", "דקרנות"]) ∧
    ((covered true c ≠ covered false c) ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 33).take 10 = ["אלא", "מאי", "סביב", "סביב", "דקרנות", "ה\"נ", "מאי", "סביב", "סביב", "דקרנות"]) ∧
    (covered false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AllAroundAndTheCornersAnalogy
