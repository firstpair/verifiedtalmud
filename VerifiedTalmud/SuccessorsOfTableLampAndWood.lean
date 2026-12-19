import VerifiedTalmud.Catalog
/-! 24b:6–10. Separate the requirement of a concluding act from the status of the act as service. -/
namespace Talmud.SuccessorsOfTableLampAndWood
open Catalog

def paragraph6 : List String := ["אלא", "מעתה", "זר", "שסידר", "את", "השלחן", "ליחייב", "איכא", "סידור", "בזיכין", "סידר", "בזיכין", "ליחייב", "איכא", "סילוק", "והקטרה"]
def paragraph7 : List String := ["זר", "שסידר", "את", "המנורה", "ליחייב", "איכא", "נתינת", "פתילה", "נתן", "פתילה", "ליחייב", "איכא", "נתינת", "שמן"]
def paragraph8 : List String := ["נתן", "שמן", "ליחייב", "איכא", "הדלקה", "הדליק", "ליחייב", "הדלקה", "לאו", "עבודה", "היא"]
def paragraph9 : List String := ["ולא", "והתניא", "(ויקרא", "א,", "ז)", "ונתנו", "בני", "אהרן", "הכהן", "אש", "על", "המזבח", "וערכו", "עצים", "על", "האש", "לימד", "על", "הצתת", "אליתא", "שלא", "תהא", "אלא", "בכהן", "כשר", "ובכלי", "שרת", "הצתת", "אליתא", "עבודה", "היא", "הדלקה", "לאו", "עבודה", "היא"]
def paragraph10 : List String := ["אלא", "מעתה", "זר", "שסידר", "את", "המערכה", "ליחייב", "איכא", "סידור", "שני", "גזירי", "עצים", "סידר", "שני", "גזירין", "ליחייב", "איכא", "סידור", "אברים"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
inductive Step where
  | table | bowls | lamp | wick | oil | light | pyre | logs
  deriving DecidableEq
def afterStep : Step → String
  | .table => "bowls"
  | .bowls => "removal and burning"
  | .lamp => "wick"
  | .wick => "oil"
  | .oil => "lighting"
  | .light => ""
  | .pyre => "logs"
  | .logs => "limbs"
def lightingService (altar : Bool) (priest : Bool) := altar && priest
def qualifies (s : Step) := afterStep s == "" && s != .light

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 47).take 2 = ["בני", "אהרן"]) else
  false

theorem textualCase (s : Step) :
    ((words.drop 2).take 4 = ["זר", "שסידר", "את", "השלחן"] ∧
     (words.drop 13).take 3 = ["איכא", "סילוק", "והקטרה"] ∧
     (words.drop 16).take 4 = ["זר", "שסידר", "את", "המנורה"] ∧
     (words.drop 27).take 3 = ["איכא", "נתינת", "שמן"] ∧
     (words.drop 33).take 2 = ["איכא", "הדלקה"] ∧
     (words.drop 37).take 4 = ["הדלקה", "לאו", "עבודה", "היא"]) ∧
    ((afterStep s = "" ↔ s = .light) ∧ qualifies s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     (words.drop 47).take 6 = ["בני", "אהרן", "הכהן", "אש", "על", "המזבח"] ∧
     (words.drop 68).take 8 = ["הצתת", "אליתא", "עבודה", "היא", "הדלקה", "לאו", "עבודה", "היא"] ∧
     (words.drop 83).take 5 = ["איכא", "סידור", "שני", "גזירי", "עצים"] ∧
     (words.drop 92).take 3 = ["איכא", "סידור", "אברים"]) ∧
    (afterStep .pyre = "logs" ∧ afterStep .logs = "limbs" ∧ afterStep .light ≠ afterStep .pyre ∧ lightingService true true = true ∧ lightingService true false = false ∧ lightingService false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuccessorsOfTableLampAndWood
