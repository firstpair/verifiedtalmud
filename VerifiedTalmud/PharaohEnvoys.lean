import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 94b:2. SOURCE the two narrative comparisons. Restrict correspondence to the proposed pairing of direct and mediated acts. -/
namespace Talmud.PharaohEnvoys
open Catalog

def parallel (king : Person) (challenge response : Prop) :=
  ((king = «pharaoh» ∧ ¬ challenge) ∨ (king = «sennacherib» ∧ challenge)) ∧ (response ↔ challenge)

def attribution2 : List String := ["פרעה", "דכתיב", "ביה", "(שמות", "ה,", "ב)", "מי", "ה'", "אשר", "אשמע", "בקולו", "נפרע", "הקב\"ה", "ממנו", "בעצמו", "דכתיב", "(שמות", "יד,", "כז)", "וינער", "ה'", "את", "מצרים", "בתוך", "הים", "וכתיב", "(חבקוק", "ג,", "טו)", "דרכת", "בים", "סוסיך", "וגו'", "סנחריב", "דכתיב", "(מלכים", "ב", "יט,", "כג)", "ביד", "מלאכיך", "חרפת", "ה'", "נפרע", "הקב\"ה", "ממנו", "ע\"י", "שליח", "דכתיב", "(מלכים", "ב", "יט,", "לה)", "ויצא", "מלאך", "ה'", "ויך", "במחנה", "אשור", "מאה", "ושמונים", "וחמשה", "אלף", "וגו'"]

def participant (p : Person) : Bool :=
  if p = «habakkuk» then decide ((attribution2.drop 26).take 1 = ["(חבקוק"]) else
  false

theorem inferKing (k : Person) (a b : Prop) (h : parallel k a b) :
    (participant «habakkuk» = true) ∧
    ((k = «pharaoh» ↔ ¬ b) ∧ (k = «sennacherib» ↔ b)) := by
  refine ⟨by decide, ?_⟩
  have n : «pharaoh» ≠ «sennacherib» := by decide
  unfold parallel at h
  grind

theorem switch (a b : Prop) : (participant «habakkuk» = true) ∧
    (parallel «pharaoh» a b ↔ parallel «sennacherib» (¬ a) (¬ b)) := by
  refine ⟨by decide, ?_⟩
  have n : «pharaoh» ≠ «sennacherib» := by decide
  simp [parallel,n,Ne.symm n]
  grind

end Talmud.PharaohEnvoys
