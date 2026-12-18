import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 84b:2. Rav Ashi argues from the position of the dissent that it does not extend to the second teaching.
MODEL: Model the editorial premise as conditional on standard grouping. A joint objection would follow both clauses. No medical claim is implied.
-/
namespace Talmud.MouthRemedyPlacement
open Catalog

def test (v : Person) (g d : Prop) (x y p : Nat) := v=«rav-ashi» ∧ (x<y ∧ x≤p ∧ (g ∧ d → y≤p))

def attribution2 : List String := ["רב", "אשי", "אמר", "מתני'", "נמי", "דיקא", "ועוד", "אמר", "רבי", "מתיא", "בן", "חרש", "החושש", "בפיו", "מטילין", "לו", "סם", "בשבת", "ולא", "פליגי", "רבנן", "עליה", "ואם", "איתא", "דפליגי", "רבנן", "עליה", "ליערבינהו", "וליתנינהו", "וליפלגו", "רבנן", "בסיפא", "ש\"מ"]

def participant (p : Person) : Bool :=
  if p = «rabbi-mattia-b-heresh» then decide ((attribution2.drop 8).take 4 = ["רבי", "מתיא", "בן", "חרש"]) else
  false

theorem criterion (g d : Prop) (x y p : Nat) (h : test «rav-ashi» g d x y p) (q : p<y) (t : d) :
    (participant «rabbi-mattia-b-heresh» = true) ∧
    (¬g ∧ ¬test «rav-ashi» True d x y p) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (x y p : Nat) (h : x≤p) (q : p<y) :
    (participant «rabbi-mattia-b-heresh» = true) ∧
    (test «rav-ashi» True True x y (p+(y-p)) ∧ ¬test «rav-ashi» True True x y p) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.MouthRemedyPlacement
