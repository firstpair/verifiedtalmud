import VerifiedTalmud.Catalog
/-! 32a:5, 32a:11. Contrast the stable with a public loss. A demand to incur forbidden impurity does not authorize recovery, and a demand to disregard an otherwise binding return does not cancel it. Rava takes the informative case to be a stable from which the animal does not stray but which is not guarded. A secure enclosure already qualifies as the destination of a return from outside. -/
namespace Talmud.TheStableAndTheConflictingInstruction
open Catalog

def paragraph5 : List String := ["מתני׳", "מצאה", "ברפת", "אין", "חייב", "בה", "ברה\"ר", "חייב", "בה", "ואם", "היתה", "בבית", "הקברות", "לא", "יטמא", "לה", "אם", "אמר", "לו", "אביו", "היטמא", "או", "שאמר", "לו", "אל", "תחזיר", "לא", "ישמע", "לו"]
def paragraph11 : List String := ["דאי", "סלקא", "דעתך", "משמרת", "השתא", "משכח", "לה", "אבראי", "מעייל", "לה", "לגואי", "משכח", "לה", "מגואי", "מבעיא", "אלא", "שמע", "מינה", "אינה", "משמרת", "שמע", "מינה:"]
def context32ap10 : List String := ["גמ׳", "אמר", "רבא", "רפת", "שאמרו", "אינה", "מתעה", "ואינה", "משמרת", "אינה", "מתעה", "מדקתני", "אינו", "חייב", "בה", "ואינה", "משמרת", "מדאיצטריך", "למיתני", "אינו", "חייב", "בה"]
def words : List String := paragraph5 ++ paragraph11

def mustRecover (lost forbidden _parentObjects : Bool) := lost && !forbidden
def novel (strays guarded : Bool) := !strays && !guarded

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context32ap10.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem instruction (lost forbidden : Bool) :
    ((words.drop 1).take 8 = ["מצאה", "ברפת", "אין", "חייב", "בה", "ברה\"ר", "חייב", "בה"] ∧
     (words.drop 20).take 9 = ["היטמא", "או", "שאמר", "לו", "אל", "תחזיר", "לא", "ישמע", "לו"]) ∧
    (mustRecover lost forbidden true = mustRecover lost forbidden false ∧ mustRecover true false true = true ∧ mustRecover true true false = false) := by
  refine ⟨by decide, ?_⟩
  cases lost <;> cases forbidden <;> decide

theorem unsecured (strays guarded : Bool) :
    (inPassage «rava» = true ∧
     (context32ap10.drop 3).take 6 = ["רפת", "שאמרו", "אינה", "מתעה", "ואינה", "משמרת"] ∧
     (words.drop 34).take 10 = ["משכח", "לה", "אבראי", "מעייל", "לה", "לגואי", "משכח", "לה", "מגואי", "מבעיא"] ∧
     (words.drop 45).take 4 = ["שמע", "מינה", "אינה", "משמרת"]) ∧
    (novel strays guarded = true ↔ strays = false ∧ guarded = false) := by
  refine ⟨by decide, ?_⟩
  cases strays <;> cases guarded <;> decide

end Talmud.TheStableAndTheConflictingInstruction
