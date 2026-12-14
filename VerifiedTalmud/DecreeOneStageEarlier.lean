import VerifiedTalmud.Catalog
/-! 21b:14–16. Number the stages zero for the form, one for the essential part and two for signing. The decree guards the stage before the decisive one. Reish Lakish reads the Mishnah of signing and attributes it to Rabbi Meir, for whom the signing witnesses effect the divorce. -/
namespace Talmud.DecreeOneStageEarlier
open Catalog

def paragraph14 : List String := ["וה\"ק", "אין", "כותבין", "טופס", "שמא", "יכתוב", "תורף", "כתבו", "לטופס", "ותלשו", "כתבו", "לתורף", "ונתנו", "לה", "כשר"]
def paragraph15 : List String := ["וריש", "לקיש", "אמר", "חתמו", "שנינו", "ורבי", "מאיר", "היא", "דאמר", "עדי", "חתימה", "כרתי"]
def paragraph16 : List String := ["והכי", "קאמר", "אין", "כותבין", "תורף", "גזירה", "שמא", "יחתום", "כתבו", "לתורף", "תלשו", "חתמו", "ונתנו", "לה", "כשר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16


def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 2 = ["וריש", "לקיש"]) else
  if p = «rabbi-meir» then decide ((words.drop 21).take 1 = ["מאיר"]) else
  false

theorem textualCase (c d : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 6 = ["אין", "כותבין", "טופס", "שמא", "יכתוב", "תורף"]) ∧
    (c = 1 → d + 1 = c → d = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c d : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 2 = ["חתמו", "שנינו"] ∧
     (words.drop 29).take 6 = ["אין", "כותבין", "תורף", "גזירה", "שמא", "יחתום"]) ∧
    (c = 2 → d + 1 = c → d = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DecreeOneStageEarlier
