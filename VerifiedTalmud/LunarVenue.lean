import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LunarVenue
open Catalog
set_option autoImplicit false

/- A comparison of the two venues in the reported incident only. -/
def answer (decree respondent : Person) (court judge : Nat) (f : Bool → Nat) :=
  decree = «rabban-yochanan-b-zakkai» ∧ respondent = «amemar» ∧
    f true = court ∧ f false = judge

def attribution3 : List String := ["מתני׳", "אמר", "ר'", "יהושע", "בן", "קרחה", "ועוד", "זאת", "התקין", "רבן", "יוחנן", "בן", "זכאי", "שאפילו", "ראש", "בית", "דין", "בכל", "מקום", "שלא", "יהו", "העדים", "הולכין", "אלא", "למקום", "הוועד:"]
def attribution4 : List String := ["גמ׳", "ההיא", "איתתא", "דאזמנוה", "לדינא", "קמיה", "דאמימר", "בנהרדעי", "אזל", "אמימר", "למחוזא", "ולא", "אזלה", "בתריה", "כתב", "פתיחא", "עילווה", "אמר", "ליה", "רב", "אשי", "לאמימר", "והא", "אנן", "תנן", "אפילו", "ראש", "בית", "דין", "בכל", "מקום", "שלא", "יהו", "העדים", "הולכין", "אלא", "למקום", "הוועד"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((attribution3.drop 3).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rav-ashi» then decide ((attribution4.drop 19).take 2 = ["רב", "אשי"]) else
  false

theorem same_destination (a b : Nat) (f : Bool → Nat)
    (h : answer «rabban-yochanan-b-zakkai» «amemar» a b f) :
    (participant «rabbi-yehoshua-b-korha» = true ∧
     participant «rav-ashi» = true) ∧
    ((∃ x, ∀ k, f k = x) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨_,_,rfl,rfl⟩ := h
  constructor
  · rintro ⟨x,e⟩
    exact (e true).trans (e false).symm
  · intro he
    refine ⟨f false,?_⟩
    intro k
    cases k <;> simp [he]

theorem fixed_court (a b c : Nat) (f g : Bool → Nat)
    (h : answer «rabban-yochanan-b-zakkai» «amemar» a b f)
    (k : answer «rabban-yochanan-b-zakkai» «amemar» a c g) :
    (participant «rabbi-yehoshua-b-korha» = true ∧
     participant «rav-ashi» = true) ∧
    (f true = g true ∧ (f false ≠ g false ↔ b ≠ c)) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨_,_,ha,hb⟩ := h
  obtain ⟨_,_,ka,kc⟩ := k
  simp [ha,hb,ka,kc]

theorem separating_incident (a b : Nat) (h : a ≠ b) :
    (participant «rabbi-yehoshua-b-korha» = true ∧
     participant «rav-ashi» = true) ∧
    (∃ f, answer «rabban-yochanan-b-zakkai» «amemar» a b f ∧ f false ≠ a) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun lunar => if lunar then a else b,⟨rfl,rfl,rfl,rfl⟩,Ne.symm h⟩

end Talmud.LunarVenue
