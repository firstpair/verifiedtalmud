import VerifiedTalmud.Catalog
/-! 14a:1. Among the three named speakers in the comparison, Rav alone denies that the school of Shammai followed its own rulings in practice. The opening anonymous reply is not counted as a fourth named view. Among the speakers other than Rabbi Yoḥanan the sole parallel for his affirmative report is Shmuel. -/
namespace Talmud.YohananAndShmuelOnShammaisPractice
open Catalog

def words : List String := ["מי", "סברת", "עשו", "ב\"ש", "כדבריהם", "לא", "עשו", "ב\"ש", "כדבריהם", "ור'", "יוחנן", "אמר", "עשו", "ועשו", "ובפלוגתא", "[דרב", "ושמואל]", "דרב", "אומר", "לא", "עשו", "ב\"ש", "כדבריהם", "ושמואל", "אמר", "עשו", "ועשו"]

def acted (p : Person) := p = «rabbi-yochanan-b-napacha» ∨ p = «shmuel-(amora)»
def panel (p : Person) := acted p ∨ p = «rav»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  if p = «rav» then decide ((words.drop 17).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 23).take 1 = ["ושמואל"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 4 = ["יוחנן", "אמר", "עשו", "ועשו"] ∧
     (words.drop 17).take 10 = ["דרב", "אומר", "לא", "עשו", "ב\"ש", "כדבריהם", "ושמואל", "אמר", "עשו", "ועשו"]) ∧
    ((panel p ∧ ¬ acted p) ↔ p = «rav») := by
  refine ⟨by decide, ?_⟩
  have h : ¬ acted «rav» := by unfold acted; decide
  unfold panel
  grind

theorem consequence (p : Person) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 4 = ["ושמואל", "אמר", "עשו", "ועשו"]) ∧
    ((acted p ∧ p ≠ «rabbi-yochanan-b-napacha») ↔ p = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  have h : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold acted
  grind

end Talmud.YohananAndShmuelOnShammaisPractice
