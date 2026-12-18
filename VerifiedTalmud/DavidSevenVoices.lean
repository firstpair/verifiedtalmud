import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29a:10. The reported correspondence with David’s seven voices allows an equal number of omissions on both sides if their reduced counts are still to match. If no new voices are added to David’s seven, adding any positive number of blessings breaks this numerical correspondence. -/
namespace Talmud.DavidSevenVoices
open Catalog

def words : List String := ["הני", "שבע", "דשבתא", "כנגד", "מי", "א\"ר", "חלפתא", "בן", "שאול", "כנגד", "שבעה", "קולות", "שאמר", "דוד", "על", "המים"]

def matched (blessings voices : Nat) := blessings = voices

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 13).take 1 = ["דוד"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-halaphta-b-shal» then decide ((words.drop 6).take 3 = ["חלפתא", "בן", "שאול"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rebbi-halaphta-b-shal» = true) ∧
    ((inPassage «king-david» = true ∧
     (words.drop 0).take 5 = ["הני", "שבע", "דשבתא", "כנגד", "מי"] ∧
     (words.drop 9).take 7 = ["כנגד", "שבעה", "קולות", "שאמר", "דוד", "על", "המים"]) ∧
    (a ≤ 7 → b ≤ 7 → (matched (7-a) (7-b) ↔ a = b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold matched
  omega

theorem consequence (n : Nat) :
    (participant «rebbi-halaphta-b-shal» = true) ∧
    ((inPassage «king-david» = true ∧
     (words.drop 9).take 7 = ["כנגד", "שבעה", "קולות", "שאמר", "דוד", "על", "המים"]) ∧
    (matched (7+n) 7 ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold matched
  omega

end Talmud.DavidSevenVoices
