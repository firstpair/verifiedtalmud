import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 97b:12-14. Rav Ashi reports a dilemma over the entire udder or the unmeasurable quantity released.
MODEL: Use sixty times the chosen volume as the numerical comparison in the translation. Allow any release through the full volume as a conservative interval. Separate the second pot rationale.
-/
namespace Talmud.UdderWorstCaseBound
open Catalog

def test (v : Person) (u p : Nat) := v=«rav-ashi» ∧ (60*u≤p)

def attribution12 : List String := ["אמר", "רב", "אשי", "כי", "הוינן", "בי", "רב", "כהנא", "איבעיא", "לן", "כי", "משערינן", "בדידיה", "משערינן", "או", "במאי", "דנפק", "מיניה", "משערינן"]
def attribution14 : List String := ["כיון", "דאמר", "רב", "יצחק", "בריה", "דרב", "משרשיא", "וכחל", "עצמו", "אסור", "שויוה", "רבנן", "כחתיכה", "דנבלה:"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution12.drop 6).take 2 = ["רב", "כהנא"]) else
  if p = «rav-yitzhak-b-rav-mesharshiyya» then decide ((attribution14.drop 2).take 5 = ["רב", "יצחק", "בריה", "דרב", "משרשיא"]) else
  false

theorem criterion (u p : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-yitzhak-b-rav-mesharshiyya» = true) ∧
    (test «rav-ashi» u p ↔ ∀ r : Nat, r≤u → 60*r≤p) := by
  refine ⟨by decide, ?_⟩
  constructor
  · simp [test] <;> grind
  · intro h
    exact ⟨rfl,h u (Nat.le_refl _)⟩

theorem boundary (u p r : Nat) (q : 60*r≤p) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-yitzhak-b-rav-mesharshiyya» = true) ∧
    (¬test «rav-ashi» u p ↔ p-60*r<60*(u-r)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.UdderWorstCaseBound
