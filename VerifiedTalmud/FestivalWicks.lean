import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 21a:12. Rav Huna excludes the listed materials throughout Hanukkah. Rav Ḥisda allows them on weekdays.
MODEL: Count eligible nights among a fixed eight and treat nights subject to Sabbath restrictions as a supplied count.
-/
namespace Talmud.FestivalWicks
open Catalog

def test (v : Person) (sabbaths : Nat) := if v=«rav-huna» then 0 else 8-sabbaths

def attribution12 : List String := ["אמר", "רב", "הונא", "פתילות", "ושמנים", "שאמרו", "חכמים", "אין", "מדליקין", "בהן", "בשבת", "אין", "מדליקין", "בהן", "בחנוכה", "בין", "בשבת", "בין", "בחול", "אמר", "רבא", "מאי", "טעמא", "דרב", "הונא", "קסבר", "כבתה", "זקוק", "לה", "ומותר", "להשתמש", "לאורה", "ורב", "חסדא", "אמר", "מדליקין", "בהן", "בחול", "אבל", "לא", "בשבת", "קסבר", "כבתה"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution12.drop 20).take 1 = ["רבא"]) else
  false

theorem band (s : Nat) (h : 1≤s) (k : s≤2) :
    (participant «rava» = true) ∧
    (test «rav-huna» s=0 ∧ 6≤test «rav-chisda» s ∧ test «rav-chisda» s≤7) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-chisda»] at * <;> omega

theorem recover (a b : Nat) (h : a≤8) (k : b≤8) :
    (participant «rava» = true) ∧
    ((test «rav-chisda» a=test «rav-chisda» b ∧ test «rav-huna» a=test «rav-huna» b) ↔ a=b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-chisda»] at * <;> omega

end Talmud.FestivalWicks
