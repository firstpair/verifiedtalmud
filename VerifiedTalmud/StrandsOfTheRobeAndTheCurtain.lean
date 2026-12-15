import VerifiedTalmud.Catalog
/-! 72a:1–4. “Sky-blue” is learned from the curtain: just as there six, so too here six. Four colours, six strands each: twenty-four. -/
namespace Talmud.StrandsOfTheRobeAndTheCurtain
open Catalog

def paragraph1 : List String := ["כליל", "תכלת", "ויליף", "תכלת", "תכלת", "מפרוכת", "מה", "להלן", "ששה", "אף", "כאן", "ששה"]
def paragraph2 : List String := ["ונילף", "משוליו", "ורמוניו", "מה", "להלן", "שמונה", "אף", "כאן", "שמונה", "דנין", "כלי", "מכלי", "ואין", "דנין", "כלי", "מתכשיט", "כלי"]
def paragraph3 : List String := ["אדרבה", "דנין", "גופו", "מגופו", "ואין", "דנין", "גופו", "מעלמא", "היינו", "דאמרינן", "לשאר", "בגדים", "שלא", "נאמר", "בהן", "שש"]
def paragraph4 : List String := ["פרכת", "עשרים", "וארבעה", "ד'", "דשיתא", "שיתא", "לא", "דינא", "ולא", "דיינא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev strandsFromCurtain : Nat := 6
abbrev curtainStrands (colors perColor : Nat) : Nat := colors * perColor

theorem textualCase (n : Nat) :
    ((words.drop 6).take 6 = ["מה", "להלן", "ששה", "אף", "כאן", "ששה"]) ∧
    (n = strandsFromCurtain → n = 6) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

theorem consequence (n : Nat) :
    ((words.drop 45).take 3 = ["פרכת", "עשרים", "וארבעה"]) ∧
    (n = curtainStrands 4 6 → n = 24) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

end Talmud.StrandsOfTheRobeAndTheCurtain
