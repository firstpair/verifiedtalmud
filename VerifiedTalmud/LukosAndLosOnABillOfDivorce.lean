import VerifiedTalmud.Catalog
/-! 11b:1–2. The first flag says the witness bears a gentile name, the second that Jews commonly bear that name. Only names such as Lukos and Los, which Jews rarely bear, were accepted, since a Jew who signed under such a name is unlikely. A gentile name that Jews commonly bear does not validate the signature; a rare one does, and a Jewish name always does. -/
namespace Talmud.LukosAndLosOnABillOfDivorce
open Catalog

def paragraph1 : List String := ["עדים", "החתומין", "על", "הגט", "ושמותן", "כשמות", "עובדי", "כוכבים", "מהו", "אמר", "ליה", "לא", "בא", "לידינו", "אלא", "לוקוס", "ולוס", "והכשרנו"]
def paragraph2 : List String := ["ודוקא", "לוקוס", "ולוס", "דלא", "שכיחי", "ישראל", "דמסקי", "בשמהתייהו", "אבל", "שמהתא", "אחריני", "דשכיחי", "ישראל", "דמסקי", "בשמהתייהו", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev validWitness (gentileName commonAmongJews : Bool) : Bool := !gentileName || commonAmongJews == false

theorem textualCase (c : Bool) :
    ((words.drop 11).take 7 = ["לא", "בא", "לידינו", "אלא", "לוקוס", "ולוס", "והכשרנו"]) ∧
    (validWitness true c = !c ∧ validWitness false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 26).take 8 = ["אבל", "שמהתא", "אחריני", "דשכיחי", "ישראל", "דמסקי", "בשמהתייהו", "לא"]) ∧
    (validWitness true true = false ∧ validWitness true false = true ∧ validWitness false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LukosAndLosOnABillOfDivorce
