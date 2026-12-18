import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 13b:25. Rabbi Eliezer the Great describes an announcement throughout a twelve by twelve mil camp.
MODEL: Test coverage by a single axis-aligned rectangle measured from the same corner in whole mil.
-/
namespace Talmud.CampAnnouncementSpan
open Catalog

def test (v : Person) (x y : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (12≤x ∧ 12≤y)

def attribution25 : List String := ["תניא", "רבי", "אליעזר", "הגדול", "אומר", "שנים", "עשר", "מיל", "על", "שנים", "עשר", "מיל", "כנגד", "מחנה", "ישראל", "בת", "קול", "משמיע", "ואומר", "וימת", "משה", "ספרא", "רבה", "דישראל", "ויש", "אומרים", "לא", "מת", "משה", "כתיב", "הכא", "וימת", "שם", "וכתיב", "התם", "(שמות", "לד,", "כח)", "ויהי", "שם", "עם", "ה'", "מה", "להלן", "עומד", "ומשמש", "אף", "כאן", "עומד", "ומשמש"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution25.drop 19).take 2 = ["וימת", "משה"]) else
  false

theorem criterion (x y : Nat) (h : test «rabbi-eliezer-b-hyrcanus» x y) :
    (participant «moses» = true) ∧
    (2*x+2*y≤48 ↔ x=12 ∧ y=12) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (h : x+y=24) :
    (participant «moses» = true) ∧
    (¬test «rabbi-eliezer-b-hyrcanus» x y ↔ x≠y) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.CampAnnouncementSpan
