import VerifiedTalmud.Catalog
/-! 41b:19. The preceding exchange between Rabbi Elazar and Rabbi Abbahu specifies a wife and an explicit declaration on her behalf. Fix public knowledge of the event to isolate these two premises in the model of a plausible offering. The answer across the page allows a privately suffered miscarriage. With the two stated premises, this possibility matters exactly when the supposed public notice is absent. The conclusion concerns possibility alone. -/
namespace Talmud.TheUnannouncedBirth
open Catalog

def words : List String := ["פשיטא"]
def context41bp18 : List String := ["א\"ר", "אלעזר", "לא", "שנו", "אלא", "שאין", "לו", "אשה", "אבל", "יש", "לו", "אשה", "אימר", "לשמה", "הוא", "עושה", "והא", "לא", "קאמר", "לשם", "עולת", "אשתי", "א\"ר", "אבהו", "באומר", "לשם", "עולת", "אשתי"]
def context42ap1 : List String := ["מהו", "דתימא", "אם", "איתא", "דילדה", "קלא", "הוה", "ליה", "קא", "משמע", "לן", "אימר", "אפולי", "אפיל:"]


def possible (hasWife explicitWords news quietLoss : Bool) := hasWife && explicitWords && (news || quietLoss)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context41bp18.drop 0).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbi-abahu» then decide ((context41bp18.drop 22).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem specification (wife said quiet : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (context42ap1.drop 5).take 3 = ["קלא", "הוה", "ליה"] ∧
     (words.drop 0).take 1 = ["פשיטא"]) ∧
    (possible wife said true quiet = true ↔ wife = true ∧ said = true) := by
  refine ⟨by decide, ?_⟩
  cases wife <;> cases said <;> cases quiet <;> decide

theorem silence (news : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (context42ap1.drop 5).take 3 = ["קלא", "הוה", "ליה"] ∧
     (context42ap1.drop 11).take 3 = ["אימר", "אפולי", "אפיל:"] ∧
     (words.drop 0).take 1 = ["פשיטא"]) ∧
    (possible true true news true ≠ possible true true news false ↔ news = false) := by
  refine ⟨by decide, ?_⟩
  cases news <;> decide

end Talmud.TheUnannouncedBirth
