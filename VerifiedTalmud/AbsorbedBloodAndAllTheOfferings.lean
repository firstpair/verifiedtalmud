import VerifiedTalmud.Catalog
/-! 97b:6–7. The first flag marks a positive command, the second a prohibition paired with a positive command on the other side. A positive command alone cannot override both. Leviticus 7:37 lists six offerings (burnt, meal, sin, guilt, inauguration, peace) and so compares them. Shmuel cites Rabbi Elazar, written ר"א and left unnamed. -/
namespace Talmud.AbsorbedBloodAndAllTheOfferings
open Catalog

def paragraph6 : List String := ["רב", "אשי", "אמר", "יקדש", "עשה", "הוא", "ואין", "עשה", "דוחה", "את", "לא", "תעשה", "ועשה"]
def paragraph7 : List String := ["אשכחן", "חטאת", "דמתקדש", "בבלוע", "שאר", "קדשים", "מנלן", "אמר", "שמואל", "משום", "ר\"א", "(ויקרא", "ז,", "לז)", "זאת", "התורה", "לעולה", "ולמנחה", "ולחטאת", "ולאשם", "ולמילואים", "ולזבח", "השלמים"]

def words : List String := paragraph6 ++ paragraph7
abbrev overrides (positive negativeAndPositive : Bool) : Bool := positive && !negativeAndPositive
abbrev offeringsListed : Nat := 6

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (p n : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 10 = ["יקדש", "עשה", "הוא", "ואין", "עשה", "דוחה", "את", "לא", "תעשה", "ועשה"]) ∧
    (overrides p n = true ↔ (p = true ∧ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 9 = ["זאת", "התורה", "לעולה", "ולמנחה", "ולחטאת", "ולאשם", "ולמילואים", "ולזבח", "השלמים"]) ∧
    (offeringsListed = 6 ∧ overrides true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbsorbedBloodAndAllTheOfferings
