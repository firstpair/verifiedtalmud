import VerifiedTalmud.Catalog
/-! 29b:5–6. Encode the proposed match between liability and one school by a shared truth value. The two opposed verdicts determine one another even though neither is explicitly assigned. Both assignments have exactly one proponent of liability. Even granting the alignment with the two schools, the number of affirmative verdicts alone cannot identify Rabbi Yoḥanan’s position. -/
namespace Talmud.YohananAndTheTwoUnassignedRulings
open Catalog

def paragraph5 : List String := ["איתמר", "מפקיר", "נזקיו", "רבי", "יוחנן", "ור\"א", "חד", "אמר", "חייב", "וחד", "אמר", "פטור"]
def paragraph6 : List String := ["לימא", "מאן", "דמחייב", "כר\"מ", "ומאן", "דפטר", "כרבנן"]

def words : List String := paragraph5 ++ paragraph6
def fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 2 = ["מפקיר", "נזקיו"] ∧
     (words.drop 6).take 6 = ["חד", "אמר", "חייב", "וחד", "אמר", "פטור"] ∧
     (words.drop 13).take 6 = ["מאן", "דמחייב", "כר\"מ", "ומאן", "דפטר", "כרבנן"]) ∧
    (fits a b = true ↔ b = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["חד", "אמר", "חייב", "וחד", "אמר", "פטור"] ∧
     (words.drop 12).take 4 = ["לימא", "מאן", "דמחייב", "כר\"מ"]) ∧
    (¬ ∃ f : Nat → Bool, ∀ a b, fits a b = true → f (a.toNat+b.toNat) = a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true false rfl).symm.trans (h false true rfl); contradiction

end Talmud.YohananAndTheTwoUnassignedRulings
