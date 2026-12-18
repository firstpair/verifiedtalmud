import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 39a:7. Rav Yosef corrects the report to Rav that winding a majority remains valid.
MODEL: Measure wound a and loose b portions in common units. Model only express coverage of this majority concession, not exclusion of valid shorter windings.
-/
namespace Talmud.WoundMajorityAllowance
open Catalog

def test (v w : Person) (a b : Nat) := v=«rav-yosef-b-chiyya» ∧ w=«rav» ∧ (b<a)

def attribution7 : List String := ["יתיב", "רבא", "וקא", "אמר", "משמיה", "דשמואל", "תכלת", "שכרך", "רובה", "כשרה", "אמר", "ליה", "רב", "יוסף", "רב", "אמרה", "ולא", "שמואל", "איתמר", "נמי", "אמר", "רב", "הונא", "בר", "יהודה", "אמר", "רב", "ששת", "אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "תכלת", "שכרך", "רובה", "כשרה"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution7.drop 1).take 1 = ["רבא"]) else
  if p = «shmuel-(amora)» then decide ((attribution7.drop 5).take 1 = ["דשמואל"]) else
  if p = «rav-huna-bar-yehuda» then decide ((attribution7.drop 21).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  if p = «rav-sheshet» then decide ((attribution7.drop 26).take 2 = ["רב", "ששת"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((attribution7.drop 29).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  false

theorem criterion (a b k : Nat) (h : k≤a) :
    (participant «rava» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-huna-bar-yehuda» = true ∧
     participant «rav-sheshet» = true ∧
     participant «rav-yirmeyah-b-abba» = true) ∧
    (test «rav-yosef-b-chiyya» «rav» (a-k) (b+k) ↔ b+2*k<a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«rav»] at * <;> omega

theorem boundary (a b : Nat) (q : test «rav-yosef-b-chiyya» «rav» a b) :
    (participant «rava» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-huna-bar-yehuda» = true ∧
     participant «rav-sheshet» = true ∧
     participant «rav-yirmeyah-b-abba» = true) ∧
    (test «rav-yosef-b-chiyya» «rav» a (b+(a-b-1)) ∧ ¬test «rav-yosef-b-chiyya» «rav» a (b+(a-b))) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«rav»] at * <;> omega

end Talmud.WoundMajorityAllowance
