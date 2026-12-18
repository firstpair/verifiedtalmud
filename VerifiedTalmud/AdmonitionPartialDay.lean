import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 16b:2-5. Rabbi’s two messages to Ḥiyya reflect opposing readings of the thirtieth day.
MODEL: Count completed whole days and whether a further day has started. Model the release condition separately from which message arrived.
-/
namespace Talmud.AdmonitionPartialDay
open Catalog

def test (v : Person) (recipient : Person) (credit started : Prop) (completed : Nat) := v=«rabi» ∧ recipient=«rabbi-chiyya» ∧ (30≤completed ∨ credit ∧ started ∧ 30≤completed+1)

def attribution2 : List String := ["יצא", "רבי", "חייא", "ושנה", "לשני", "בני", "אחיו", "בשוק", "לרב", "ולרבה", "בר", "בר", "חנה", "שמע", "ר'", "איקפד", "אתא", "ר'", "חייא", "לאיתחזויי", "ליה", "א\"ל", "עייא", "מי", "קורא", "לך", "בחוץ", "ידע", "דנקט", "מילתא", "בדעתיה", "נהג", "נזיפותא", "בנפשיה", "תלתין", "יומין"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution2.drop 8).take 1 = ["לרב"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution2.drop 9).take 4 = ["ולרבה", "בר", "בר", "חנה"]) else
  false

theorem criterion (s : Prop) (c : Nat) :
    (participant «rav» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (test «rabi» «rabbi-chiyya» True s c ∧ ¬test «rabi» «rabbi-chiyya» False s c ↔ s ∧ c=29) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

theorem boundary (c : Nat) :
    (participant «rav» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (test «rabi» «rabbi-chiyya» True True c ↔ test «rabi» «rabbi-chiyya» False False (c+1)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

end Talmud.AdmonitionPartialDay
