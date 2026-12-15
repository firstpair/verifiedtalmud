import VerifiedTalmud.Catalog
/-! 57a:11–13. The local disagreement concerns an unfit act. Keep the subsequent timing argument separate. Model the analogy as transferring parity between enabling and atoning rites. Opposite absolute assignments can still exhibit parity. -/
namespace Talmud.TheEnablingAndAtoningRitesInTwoDomains
open Catalog

def paragraph11 : List String := ["עד", "כאן", "לא", "פליגי", "אלא", "מר", "סבר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה", "ומר", "סבר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה", "דכולי", "עלמא", "מיהא", "מחיים", "לא", "מיתסרא"]
def paragraph12 : List String := ["תנאי", "היא", "דתנא", "דבי", "ר'", "ישמעאל", "נאמר", "מכשיר", "ומכפר", "מבפנים", "ונאמר", "מכשיר", "ומכפר", "בחוץ"]
def paragraph13 : List String := ["מה", "מכשיר", "ומכפר", "האמור", "בפנים", "עשה", "בו", "מכשיר", "כמכפר", "אף", "מכשיר", "ומכפר", "האמור", "בחוץ", "עשה", "בו", "מכשיר", "כמכפר"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev counts60 (accepts fit : Bool) := fit || accepts
abbrev analogous60 (inside outside : Bool × Bool) := (inside.1 = inside.2 → outside.1 = outside.2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 31).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 15 = ["מר", "סבר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה", "ומר", "סבר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]) ∧
    (counts60 true f ≠ counts60 false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i o : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 32).take 8 = ["נאמר", "מכשיר", "ומכפר", "מבפנים", "ונאמר", "מכשיר", "ומכפר", "בחוץ"] ∧
     (words.drop 45).take 13 = ["עשה", "בו", "מכשיר", "כמכפר", "אף", "מכשיר", "ומכפר", "האמור", "בחוץ", "עשה", "בו", "מכשיר", "כמכפר"]) ∧
    (analogous60 (i,i) (o,o) ∧ (analogous60 (i,i) (o,!o) ↔ False)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

end Talmud.TheEnablingAndAtoningRitesInTwoDomains
