import VerifiedTalmud.Catalog
/-! 110a:15–16. A true flag means the offering was placed on a rock outside the Temple. Rabbi Shimon holds the person liable either way. A true flag marks a substance of the same kind. -/
namespace Talmud.OfferingOnRock
open Catalog

def paragraph15 : List String := ["ור'", "יוחנן", "אמר", "אפילו", "תימא", "שלא", "הפכן", "והא", "מני", "רבי", "שמעון", "היא", "דאמר", "אפילו", "העלו", "על", "הסלע", "חייב"]
def paragraph16 : List String := ["רב", "אמר", "מין", "במינו", "אינו", "חוצץ:"]

def words : List String := paragraph15 ++ paragraph16
abbrev liable (_onRock : Bool) := true
abbrev interposes (sameKind : Bool) := !sameKind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 1 = ["שמעון"]) else
  if p = «rav» then decide ((words.drop 18).take 2 = ["רב", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 5 = ["אפילו", "העלו", "על", "הסלע", "חייב"]) ∧
    (liable r = liable (!r)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 4 = ["מין", "במינו", "אינו", "חוצץ:"]) ∧
    (interposes s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OfferingOnRock
