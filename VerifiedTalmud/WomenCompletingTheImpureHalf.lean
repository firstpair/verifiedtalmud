import VerifiedTalmud.Catalog
/-! 79b:11–12. The baraita is read as a community in which the women complete the impure half. With fifty pure and forty impure men, ten impure women make the halves equal; the numbers are illustrative. This tanna holds women’s participation on the first Pesaḥ optional, so the women are removed from the count; the impure men are then a minority and are deferred to the second Pesaḥ. A true half without women is not deferred. -/
namespace Talmud.WomenCompletingTheImpureHalf
open Catalog

def paragraph11 : List String := ["לרב", "וללישנא", "בתרא", "דרב", "כהנא", "הא", "דתנא", "טהורין", "עושין", "את", "הראשון", "וטמאין", "את", "השני", "היכי", "מתרצי", "לה", "כגון", "שהיו", "ישראל", "מחצה", "טהורין", "ומחצה", "טמאין", "ונשים", "משלימות", "לטמאים"]
def paragraph12 : List String := ["וקסבר", "נשים", "בראשון", "רשות", "דל", "נשים", "מטמאין", "והוו", "להו", "טמאין", "מיעוטא", "ומיעוטא", "ידחו", "לפסח", "שני"]

def words : List String := paragraph11 ++ paragraph12
abbrev halves (pure impureMen women : Nat) : Bool := pure == impureMen + women
abbrev deferredToSecond (pure impureMen _women : Nat) : Bool := decide (impureMen < pure)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["לרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 24).take 3 = ["ונשים", "משלימות", "לטמאים"]) ∧
    (halves 50 40 10 = true ∧ halves 50 50 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 31).take 7 = ["דל", "נשים", "מטמאין", "והוו", "להו", "טמאין", "מיעוטא"]) ∧
    (deferredToSecond 50 40 10 = true ∧ deferredToSecond 50 50 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomenCompletingTheImpureHalf
