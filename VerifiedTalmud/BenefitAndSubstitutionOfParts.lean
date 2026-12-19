import VerifiedTalmud.Catalog
/-! 10a:9–10. Rabbi Abbahu reports Rabbi Yoḥanan. Compare assigning the choice to the supplier of the gift with assigning it to the owner of the exempted produce. Use numerical identities. Represent exactly the cross-kind substitutions listed here. This does not decide the status of same-kind pairs. -/
namespace Talmud.BenefitAndSubstitutionOfParts
open Catalog

def paragraph9 : List String := ["תורם", "משלו", "על", "של", "אחרים", "טובת", "הנאה", "שלו", "מ\"ט", "אמר", "קרא", "(דברים", "כו,", "יב)", "את", "כל", "מעשר", "תבואתך", "ונתת", "וגו'"]
def paragraph10 : List String := ["מתני׳", "אין", "ממירין", "לא", "אברין", "בעוברין", "ולא", "עוברין", "באברים", "ולא", "עוברין", "ואברים", "בשלימים", "ולא", "שלימים", "בהן"]

def words : List String := paragraph9 ++ paragraph10
def context10ap8 : List String := ["מאי", "הוי", "עלה", "תא", "שמע", "דאמר", "ר'", "אבהו", "אמר", "רבי", "יוחנן", "מקדיש", "מוסיף", "חומש", "ומתכפר", "עושה", "תמורה"]
def chooses (supplier owner : Nat) (byGift : Bool) := if byGift then supplier else owner
inductive UnitKind where
  | limb | fetus | whole
  deriving DecidableEq
def barred (x y : UnitKind) := x != y
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context10ap8.drop 6).take 2 = ["ר'", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context10ap8.drop 9).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (s o : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["תורם", "משלו", "על", "של", "אחרים", "טובת", "הנאה", "שלו"] ∧
     (words.drop 14).take 5 = ["את", "כל", "מעשר", "תבואתך", "ונתת"]) ∧
    (chooses s o true ≠ chooses s o false ↔ s ≠ o) := by
  refine ⟨by decide, ?_⟩
  simp [chooses]

theorem consequence (x y : UnitKind) :
    ((words.drop 21).take 8 = ["אין", "ממירין", "לא", "אברין", "בעוברין", "ולא", "עוברין", "באברים"] ∧
     (words.drop 29).take 7 = ["ולא", "עוברין", "ואברים", "בשלימים", "ולא", "שלימים", "בהן"]) ∧
    (barred x y = barred y x ∧ (barred x y = false ↔ x = y)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.BenefitAndSubstitutionOfParts
