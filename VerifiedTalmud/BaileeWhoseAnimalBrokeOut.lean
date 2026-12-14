import VerifiedTalmud.Catalog
/-! 13b:20–21. The flags mark a forewarned animal and that it broke out without his fault. A forewarned animal in his care costs full damage; an innocuous one, half. The flags mark that the animal is in the bailee’s keeping and that it broke out at night or bandits broke the pen. Then he is exempt. The baraita is cited to explain Rav’s reading of the mishna. -/
namespace Talmud.BaileeWhoseAnimalBrokeOut
open Catalog

def paragraph20 : List String := ["הניחא", "לשמואל", "אלא", "לרב", "דאמר", "תנא", "שור", "וכל", "מילי", "דשור", "חב", "המזיק", "לאתויי", "מאי"]
def paragraph21 : List String := ["לאתויי", "הא", "דת\"ר", "כשהזיק", "חב", "המזיק", "להביא", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר", "שהזיקה", "בהמה", "ברשותן", "תם", "משלם", "חצי", "נזק", "ומועד", "משלם", "נזק", "שלם", "נפרצה", "בלילה", "או", "שפרצוה", "לסטין", "ויצתה", "והזיקה", "פטור"]

def words : List String := paragraph20 ++ paragraph21
abbrev fullDamage (forewarned brokeOut : Bool) : Bool := forewarned && !brokeOut
abbrev baileeLiable (inTheirCare brokeOut : Bool) : Bool := inTheirCare && !brokeOut

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["הניחא", "לשמואל"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["אלא", "לרב", "דאמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 8 = ["תם", "משלם", "חצי", "נזק", "ומועד", "משלם", "נזק", "שלם"]) ∧
    (fullDamage true false = true ∧ fullDamage false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 8 = ["נפרצה", "בלילה", "או", "שפרצוה", "לסטין", "ויצתה", "והזיקה", "פטור"]) ∧
    (baileeLiable true true = false ∧ baileeLiable true false = true ∧ baileeLiable false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BaileeWhoseAnimalBrokeOut
