import VerifiedTalmud.Catalog
/-! 56a:14–15. Index the textual bases of the moisture requirement. Group mucus with saliva under the spittle comparison and distinguish the separate reference to a flow. Both carcass classes use this reasoning. The separate criterion for semen is its stated fitness for generation. -/
namespace Talmud.MoistureAndSourceAnalogies
open Catalog

def paragraph14 : List String := ["מטמאין", "לחין", "זב", "דכתיב", "(ויקרא", "טו,", "ג)", "רר", "בשרו", "כיחו", "וניעו", "ורוקו", "דכתיב", "(ויקרא", "טו,", "ח)", "כי", "ירוק", "הזב", "כעין", "רוק"]
def paragraph15 : List String := ["שרץ", "(ויקרא", "יא)", "במותם", "אמר", "רחמנא", "כעין", "מיתה", "שכבת", "זרע", "הראויה", "להזריע", "נבלה", "דכתיב", "(ויקרא", "יא,", "לט)", "כי", "ימות", "כעין", "מיתה"]

def words : List String := paragraph14 ++ paragraph15
inductive Item where
  | discharge | saliva | creepingCarcass | semen | animalCarcass
  deriving DecidableEq
inductive Ground where
  | flow | spittle | death | generative
  deriving DecidableEq
def basis : Item → Ground
  | .discharge => .flow
  | .saliva => .spittle
  | .creepingCarcass | .animalCarcass => .death
  | .semen => .generative

theorem textualCase  :
    ((words.drop 0).take 2 = ["מטמאין", "לחין"] ∧
     (words.drop 7).take 2 = ["רר", "בשרו"] ∧
     (words.drop 19).take 2 = ["כעין", "רוק"]) ∧
    (basis .discharge = .flow ∧ basis .saliva = .spittle) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Item) :
    ((words.drop 24).take 5 = ["במותם", "אמר", "רחמנא", "כעין", "מיתה"] ∧
     (words.drop 29).take 4 = ["שכבת", "זרע", "הראויה", "להזריע"] ∧
     (words.drop 38).take 4 = ["כי", "ימות", "כעין", "מיתה"]) ∧
    ((basis x = .death ↔ x = .creepingCarcass ∨ x = .animalCarcass) ∧ basis .semen = .generative) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.MoistureAndSourceAnalogies
