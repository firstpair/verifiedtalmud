import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Shevuot 34a:9–15. Two candidate distinctions concerning
a false oath of testimony. MODEL: the fine distinction is made explicit
in Davidson at :15. Test land with and without Rabbi Yohanan's
qualification. No model for mixed claims. -/
namespace Talmud.LandAndFines
open Catalog

inductive Claim | money | land | fine deriving DecidableEq
open Claim
def answer (reader : Option Person) (sage : Person) (q : Claim) :=
  q = money ∨ (sage = «rabbi-eliezer-b-hyrcanus» ∧ (q = fine ∨ (q = land ∧ reader = none)))

def cite0 : List String := ["מאי", "בינייהו", "בין", "ר\"א", "ובין", "ר\"ע"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((cite0.drop 2).take 3 = ["בין", "ר\"א", "ובין"]) else
  if p = «rabbi-akiva» then decide ((cite0.drop 4).take 2 = ["ובין", "ר\"ע"]) else
  false

theorem first (q : Claim) :
    (answer none «rabbi-eliezer-b-hyrcanus» q ∧ ¬ answer none «rabbi-akiva» q) ↔ q ≠ money := by
  cases q <;> simp [answer,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»]

theorem second (q : Claim) :
    (answer (some «rabbi-yochanan-b-napacha») «rabbi-eliezer-b-hyrcanus» q ∧ ¬ answer (some «rabbi-yochanan-b-napacha») «rabbi-akiva» q) ↔ q = fine := by
  cases q <;> simp [answer,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»]

theorem change (q : Claim) :
    ¬ (answer none «rabbi-eliezer-b-hyrcanus» q ↔ answer (some «rabbi-yochanan-b-napacha») «rabbi-eliezer-b-hyrcanus» q) ↔ q = land := by
  cases q <;> simp [answer]

theorem stable (q : Claim) :
    answer none «rabbi-akiva» q ↔ answer (some «rabbi-yochanan-b-napacha») «rabbi-akiva» q := by
  simp [answer,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»]

def separates (tests : List Claim) (p r : Option Person) :=
  ∃ q ∈ tests, ¬ (answer p «rabbi-eliezer-b-hyrcanus» q ↔ answer r «rabbi-akiva» q)

private theorem reliable_core (tests : List Claim) :
    (separates tests none none ∧ separates tests (some «rabbi-yochanan-b-napacha») (some «rabbi-yochanan-b-napacha»)) ↔ fine ∈ tests := by
  constructor
  · rintro ⟨_,q,h,e⟩; cases q <;> simp_all [answer,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»]
  · intro h
    constructor <;> exact ⟨fine,h,by simp [answer,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»]⟩

theorem reliable (tests : List Claim) :
    (participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-akiva» = true) ∧
    ((separates tests none none ∧ separates tests (some «rabbi-yochanan-b-napacha») (some «rabbi-yochanan-b-napacha»)) ↔ fine ∈ tests) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨_,q,h,e⟩; cases q <;> simp_all [answer,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»]
  · intro h
    constructor <;> exact ⟨fine,h,by simp [answer,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»]⟩

theorem identify (x y : Option Person) (a : x = none ∨ x = some «rabbi-yochanan-b-napacha»)
    (b : y = none ∨ y = some «rabbi-yochanan-b-napacha») :
    (answer x «rabbi-eliezer-b-hyrcanus» land ↔ answer y «rabbi-eliezer-b-hyrcanus» land) ↔ x = y := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp [answer]

theorem distinction (x y : Option Person) (p r : Person)
    (a : p = «rabbi-eliezer-b-hyrcanus» ∨ p = «rabbi-akiva») (b : r = «rabbi-eliezer-b-hyrcanus» ∨ r = «rabbi-akiva») :
    (answer x p fine ↔ answer y r fine) ↔ p = r := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp [answer,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»]

end Talmud.LandAndFines
