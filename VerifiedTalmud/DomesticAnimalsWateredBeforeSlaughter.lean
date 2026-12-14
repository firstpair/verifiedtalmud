import VerifiedTalmud.Catalog
/-! 40a:14–15. The flags mark an animal that sleeps in town and a Festival day. Domestic animals are those that sleep in town; animals of the open country are set aside on a Festival. It teaches in passing that one should water an animal and then slaughter it, because the hide then comes off easily; watering helps only an animal that is then slaughtered. -/
namespace Talmud.DomesticAnimalsWateredBeforeSlaughter
open Catalog

def paragraph14 : List String := ["מתני׳", "אין", "משקין", "ושוחטין", "את", "המדבריות", "אבל", "משקין", "ושוחטין", "את", "הבייתות", "אלו", "הן", "בייתות", "הלנות", "בעיר", "מדבריות", "הלנות", "באפר:"]
def paragraph15 : List String := ["גמ׳", "למה", "לי", "למימר", "משקין", "ושוחטין", "מילתא", "אגב", "אורחיה", "קמ\"ל", "דלשקי", "אינש", "בהמתו", "והדר", "לשחוט", "משום", "סרכא", "דמשכא"]

def words : List String := paragraph14 ++ paragraph15
abbrev permitted (sleepsInTown festival : Bool) : Bool := sleepsInTown || !festival
abbrev easyFlaying (wateredFirst slaughtered : Bool) : Bool := wateredFirst && slaughtered

theorem textualCase (f : Bool) :
    ((words.drop 11).take 5 = ["אלו", "הן", "בייתות", "הלנות", "בעיר"]) ∧
    (permitted false true = false ∧ permitted true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    ((words.drop 29).take 5 = ["דלשקי", "אינש", "בהמתו", "והדר", "לשחוט"]) ∧
    (easyFlaying true s = s ∧ easyFlaying false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DomesticAnimalsWateredBeforeSlaughter
