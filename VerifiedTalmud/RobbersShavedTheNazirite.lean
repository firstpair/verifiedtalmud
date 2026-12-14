import VerifiedTalmud.Catalog
/-! 39b:2–3. Not if enough hair was left to bend its tip to its root. The first flag marks that much left, the second shaving by robbers. He learns it from the shaving of impurity, which comes after seven days. -/
namespace Talmud.RobbersShavedTheNazirite
open Catalog

def paragraph2 : List String := ["ואלא", "הא", "דתניא", "נזיר", "שגילחוהו", "לסטים", "ושיירו", "בו", "כדי", "לכוף", "ראשו", "לעיקרו", "אינו", "סותר", "ואי", "סלקא", "דעתך", "מלתחת", "רבי", "ליסתור", "כגון", "שגילחוהו", "אחר", "מלאת", "ומני", "רבי", "אליעזר", "היא", "דאמר", "כל", "אחר", "מלאת", "ז'", "סותר"]
def paragraph3 : List String := ["מ\"ט", "דר\"א", "יליף", "תגלחת", "טהרה", "מתגלחת", "טומאה", "מה", "תגלחת", "טומאה", "שבעה", "אף", "תגלחת", "טהרה", "שבעה"]

def words : List String := paragraph2 ++ paragraph3
abbrev voidsNazirite (leftToBend shavedByRobbers : Bool) := shavedByRobbers && !leftToBend
abbrev purityShavingDays (impurityDays : Nat) : Nat := impurityDays

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 3 = ["ומני", "רבי", "אליעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 8 = ["ושיירו", "בו", "כדי", "לכוף", "ראשו", "לעיקרו", "אינו", "סותר"]) ∧
    (voidsNazirite true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 41).take 8 = ["מה", "תגלחת", "טומאה", "שבעה", "אף", "תגלחת", "טהרה", "שבעה"]) ∧
    (i = 7 → purityShavingDays i = 7) := by
  refine ⟨by decide, ?_⟩
  unfold purityShavingDays
  omega

end Talmud.RobbersShavedTheNazirite
