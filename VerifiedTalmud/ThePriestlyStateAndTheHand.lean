import VerifiedTalmud.Catalog
/-! 10a:19. Assume a priest receiving blood. In the absence of a right-hand requirement, the term still requires priestly service in the prescribed vestments. Varying the hand cannot compensate for their absence. Abaye cites Rabbi Shimon’s acceptance of left-handed sprinkling as well as collection. Holding other prerequisites fixed, adding a right-hand requirement would reject exactly the vested left-handed case that otherwise passes. -/
namespace Talmud.ThePriestlyStateAndTheHand
open Catalog

def words : List String := ["אלא", "כהן", "למה", "לי", "בכהונו"]
def context10ap18 : List String := ["ומי", "בעי", "רבי", "שמעון", "תרתי", "והתניא", "ר\"ש", "אומר", "כל", "מקום", "שנאמרה", "יד", "אינה", "אלא", "ימין", "אצבע", "אינה", "אלא", "ימין", "אצבע", "לא", "בעיא", "כהונה", "כהונ'", "בעי'", "אצבע"]
def context10bp1 : List String := ["והרי", "זריקה", "דלא", "כתב", "ביה", "אלא", "כהונה", "ותנן", "זרק", "בשמאל", "פסול", "ולא", "פליג", "ר'", "שמעון", "אמר", "אביי", "פליג", "בברייתא", "דתניא", "קבל", "בשמאל", "פסול", "ור\"ש", "מכשיר", "זרק", "בשמאל", "פסול", "ורבי", "שמעון", "מכשיר"]
def context10ap16 : List String := ["והרי", "קבלה", "דבר", "המעכב", "כפרה", "הוא", "וכתב", "בה", "כהונה", "דכתיב", "(ויקרא", "א,", "ה)", "והקריבו", "בני", "אהרן", "הכהנים", "את", "הדם", "זו", "קבלת", "הדם", "ותנן", "קבל", "בשמאל", "פסל", "ורבי", "שמעון", "מכשיר"]


def valid (vested right fingerRequired : Bool) :=
  vested && (right || !fingerRequired)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context10ap18.drop 2).take 3 = ["רבי", "שמעון", "תרתי"]) else
  if p = «abaye» then decide ((context10bp1.drop 15).take 2 = ["אמר", "אביי"]) else
  false

theorem capacity (v r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context10ap16.drop 23).take 6 = ["קבל", "בשמאל", "פסל", "ורבי", "שמעון", "מכשיר"] ∧
     (context10ap18.drop 19).take 4 = ["אצבע", "לא", "בעיא", "כהונה"] ∧
     (words.drop 0).take 5 = ["אלא", "כהן", "למה", "לי", "בכהונו"]) ∧
    (valid v r false = v ∧ valid false r true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

theorem sprinkling (v r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (context10bp1.drop 25).take 6 = ["זרק", "בשמאל", "פסול", "ורבי", "שמעון", "מכשיר"] ∧
     (words.drop 1).take 4 = ["כהן", "למה", "לי", "בכהונו"]) ∧
    (valid v r false ≠ valid v r true ↔ v = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

end Talmud.ThePriestlyStateAndTheHand
