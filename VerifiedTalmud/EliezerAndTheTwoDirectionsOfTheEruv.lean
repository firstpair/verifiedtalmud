import VerifiedTalmud.Catalog
/-! 38a:2–3. Rabbi Eliezer permits different directions for the two days. Under the one-direction test, reversing east and west on the second day preserves a matching pair only if both days were spent at home. In a model with east, west and home, every schedule rejected by the same-choice test is either a swap between the two directions or a schedule with precisely one day at home. -/
namespace Talmud.EliezerAndTheTwoDirectionsOfTheEruv
open Catalog

def paragraph2 : List String := ["מתני׳", "רבי", "אליעזר", "אומר", "יו\"ט", "הסמוך", "לשבת", "בין", "מלפניה", "ובין", "מלאחריה", "מערב", "אדם", "שני", "עירובין", "ואומר", "עירובי", "בראשון", "למזרח", "ובשני", "למערב", "בראשון", "למערב", "ובשני", "למזרח", "עירובי", "בראשון", "ובשני", "כבני", "עירי", "עירובי", "בשני", "ובראשון", "כבני", "עירי"]
def paragraph3 : List String := ["וחכ\"א", "או", "מערב", "לרוח", "אחת", "או", "אינו", "מערב", "כל", "עיקר", "או", "מערב", "לשני", "ימים", "או", "אינו", "מערב", "כל", "עיקר"]

def words : List String := paragraph2 ++ paragraph3
inductive Direction where
 | east | west | home
 deriving DecidableEq
def swap : Direction → Direction
 | .east => .west
 | .west => .east
 | .home => .home
def same (a b : Direction) := a == b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (d : Direction) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 5 = ["עירובי", "בראשון", "למזרח", "ובשני", "למערב"] ∧
     (words.drop 21).take 4 = ["בראשון", "למערב", "ובשני", "למזרח"] ∧
     (words.drop 37).take 3 = ["מערב", "לרוח", "אחת"]) ∧
    (same d (swap d) = true ↔ d = .home) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (x y : Direction) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 5 = ["עירובי", "בראשון", "ובשני", "כבני", "עירי"] ∧
     (words.drop 30).take 5 = ["עירובי", "בשני", "ובראשון", "כבני", "עירי"] ∧
     (words.drop 45).take 4 = ["או", "מערב", "לשני", "ימים"]) ∧
    (same x y = false ↔ (x ≠ .home ∧ y = swap x) ∨ ((x = .home) ↔ y ≠ .home)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.EliezerAndTheTwoDirectionsOfTheEruv
