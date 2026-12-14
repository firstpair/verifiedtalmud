import VerifiedTalmud.Catalog
/-! 9a:14–15. The flags mark semen and the person formed from it. Semen is impure, the person formed from it pure. The flags mark that a man touches the water of sprinkling and that it is sprinkled on him. The one sprinkled on is pure; one who touches is impure. ר״א here is Rabbi Elazar, the Amora paired with Rabbi Yoḥanan, as the English has it. -/
namespace Talmud.SemenAndTheWaterOfSprinkling
open Catalog

def paragraph14 : List String := ["ורבנן", "א\"ר", "יוחנן", "זו", "שכבת", "זרע", "שהוא", "טמא", "ואדם", "הנוצר", "ממנו", "טהור"]
def paragraph15 : List String := ["ור\"א", "אומר", "אלו", "מי", "הנדה", "שהמזה", "ומזין", "עליו", "טהור", "ונוגע", "טמא", "ומזה", "טהור", "והכתיב", "(במדבר", "יט,", "כא)", "ומזה", "מי", "הנדה", "יכבס", "בגדיו", "מאי", "מזה", "נוגע"]

def words : List String := paragraph14 ++ paragraph15
abbrev impureThing (isSemen isPerson : Bool) : Bool := isSemen && !isPerson
abbrev impureByWater (toucher sprinkledOn : Bool) : Bool := toucher && !sprinkledOn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 4 = ["א\"ר", "יוחנן", "זו", "שכבת"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 3 = ["ור\"א", "אומר", "אלו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 9 = ["זו", "שכבת", "זרע", "שהוא", "טמא", "ואדם", "הנוצר", "ממנו", "טהור"]) ∧
    (impureThing true false = true ∧ impureThing s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 6 = ["שהמזה", "ומזין", "עליו", "טהור", "ונוגע", "טמא"]) ∧
    (impureByWater true false = true ∧ impureByWater t true = false ∧ impureByWater false s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.SemenAndTheWaterOfSprinkling
