import VerifiedTalmud.Catalog
/-! 35a:11–12. Measured in half olive-bulks: intent to eat half and burn half is valid, since eating and burning do not combine; an olive-bulk of either one counts. The first tanna rules it valid and Rabbi Eliezer disqualifies; anyone the model marks as disqualifying is Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.HalfOliveEatingAndHalfOliveBurning
open Catalog

def paragraph11 : List String := ["מתני׳", "השוחט", "את", "הזבח", "לאכול", "דבר", "שאין", "דרכו", "לאכול", "ולהקטיר", "דבר", "שאין", "דרכו", "להקטיר", "כשר", "ורבי", "אליעזר", "פוסל"]
def paragraph12 : List String := ["לאכול", "דבר", "שדרכו", "לאכול", "ולהקטיר", "דבר", "שדרכו", "להקטיר", "פחות", "מכזית", "כשר", "לאכול", "כחצי", "זית", "ולהקטיר", "כחצי", "זית", "כשר", "שאין", "אכילה", "והקטרה", "מצטרפין"]

def words : List String := paragraph11 ++ paragraph12
abbrev combine (eat burn : Nat) : Bool := decide (eat ≥ 2) || decide (burn ≥ 2)
abbrev disqualifier (p : Person) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 3 = ["ורבי", "אליעזר", "פוסל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 4 = ["שאין", "אכילה", "והקטרה", "מצטרפין"]) ∧
    (combine 1 1 = false ∧ combine 2 0 = true ∧ combine 0 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 3 = ["ורבי", "אליעזר", "פוסל"]) ∧
    (∀ p : Person, disqualifier p = true → p = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.HalfOliveEatingAndHalfOliveBurning
