import VerifiedTalmud.Catalog
/-! 21b:17. Adopt the objection’s premise that an owner observing these particular losses despairs. In the ordinary reading only the covert taking leaves the awareness premise missing. His answer treats both human examples as visible forms of robbery. All three examples can then fit actual awareness without establishing that anticipated despair suffices. -/
namespace Talmud.AnArmedThiefAndTheJordan
open Catalog

def words : List String := ["תא", "שמע", "הגנב", "שנטל", "מזה", "ונתן", "לזה", "וכן", "גזלן", "שנטל", "מזה", "ונתן", "לזה"]

def context22ap2 : List String := ["בשלמא", "גזלן", "וירדן", "דקא", "חזי", "להו", "ומיאש", "אלא", "גנב", "מי", "קא", "חזי", "ליה", "דמיאש", "תרגמה", "רב", "פפא", "בלסטים", "מזוין", "אי", "הכי", "היינו", "גזלן", "תרי", "גווני", "גזלן"]
def context22ap1 : List String := ["וכן", "ירדן", "שנטל", "מזה", "ונתן", "לזה", "מה", "שנטל", "נטל", "ומה", "שנתן", "נתן"]
inductive Taking where
  | theft | robbery | river
  deriving DecidableEq
def visible (armed : Bool) : Taking → Bool
  | .theft => armed
  | _ => true
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context22ap2.drop 14).take 5 = ["תרגמה", "רב", "פפא", "בלסטים", "מזוין"]) else
  false

theorem textualCase (t : Taking) :
    ((words.drop 2).take 5 = ["הגנב", "שנטל", "מזה", "ונתן", "לזה"] ∧
     (words.drop 7).take 6 = ["וכן", "גזלן", "שנטל", "מזה", "ונתן", "לזה"]) ∧
    (((context22ap1.drop 0).take 12 = ["וכן", "ירדן", "שנטל", "מזה", "ונתן", "לזה", "מה", "שנטל", "נטל", "ומה", "שנתן", "נתן"] ∧ (context22ap2.drop 0).take 7 = ["בשלמא", "גזלן", "וירדן", "דקא", "חזי", "להו", "ומיאש"]) ∧ (visible false t = false ↔ t = .theft)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (armed : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 5 = ["הגנב", "שנטל", "מזה", "ונתן", "לזה"]) ∧
    (((context22ap1.drop 0).take 12 = ["וכן", "ירדן", "שנטל", "מזה", "ונתן", "לזה", "מה", "שנטל", "נטל", "ומה", "שנתן", "נתן"] ∧ (context22ap2.drop 0).take 7 = ["בשלמא", "גזלן", "וירדן", "דקא", "חזי", "להו", "ומיאש"] ∧ (context22ap2.drop 23).take 3 = ["תרי", "גווני", "גזלן"]) ∧ ((∀ t, visible armed t = true) ↔ armed = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    exact h .theft
  · rintro rfl t
    cases t <;> decide

end Talmud.AnArmedThiefAndTheJordan
