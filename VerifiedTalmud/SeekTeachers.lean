import VerifiedTalmud.Catalog
/-! Sanhedrin 32b:10. Five stops in the list of academies. A partial itinerary suffices to witness the repeated name. -/
namespace Talmud.SeekTeachers
open Catalog

def run : List String := ["אחר", "רבי", "עקיבא", "לבני", "ברק", "אחר", "רבי", "מתיא", "לרומי", "אחר", "רבי", "חנניא", "בן", "תרדיון", "לסיכני"]

def stops : List (Person × String) :=
  [(«rabbi-yehoshua-b-hananyah»,"לפקיעין"), («rabban-gamliel»,"ליבנא"), («rabbi-akiva»,"לבני ברק"), («rabbi-hananyah-b-teradyon»,"לסיכני"), («rabbi-yehoshua-b-hananyah»,"לגולה")]
theorem repeated (p : Person) :
    (∃ a b : String, (p,a) ∈ stops ∧ (p,b) ∈ stops ∧ a ≠ b) ↔ p = «rabbi-yehoshua-b-hananyah» := by
  constructor
  · rintro ⟨a,b,h,k,n⟩
    have distinct : «rabban-gamliel» ≠ «rabbi-akiva» ∧ «rabban-gamliel» ≠ «rabbi-hananyah-b-teradyon» ∧ «rabbi-akiva» ≠ «rabbi-hananyah-b-teradyon» := by decide
    simp [stops] at h k
    grind
  · rintro rfl
    exact ⟨"לפקיעין","לגולה",by decide,by decide,by decide⟩
theorem sikni (p : Person) : (p,"לסיכני") ∈ stops ↔ p = «rabbi-hananyah-b-teradyon» := by
  simp [stops]
theorem neighbors :
    (run.take 5).getLast? = some "ברק" ∧ run.getLast? = some "לסיכני" ∧
    («rabbi-akiva»,"לבני ברק") ∈ stops ∧ («rabbi-hananyah-b-teradyon»,"לסיכני") ∈ stops := by decide

end Talmud.SeekTeachers
