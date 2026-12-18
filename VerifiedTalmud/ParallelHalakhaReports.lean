import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 60a:4. Rav Huna and Rav Giddel both report Rav’s adoption of the disqualifying view.
MODEL: For the disputed marriage model applicability of each transmission separately. Either accepted report supports disqualification in that case. Do not assume independent underlying authorities.
-/
namespace Talmud.ParallelHalakhaReports
open Catalog

def test (v w z : Person) (h g d : Prop) := v=«rav-huna» ∧ w=«rav-giddel» ∧ z=«rav» ∧ (h → d) ∧ (g → d)

def attribution4 : List String := ["אנוסת", "חבירו", "ומפותת", "חבירו", "לא", "ישא", "ואם", "נשא", "ר'", "אלעזר", "בן", "יעקב", "אומר", "הולד", "חלל", "וחכמים", "אומרים", "הולד", "כשר:", "אמר", "רב", "הונא", "אמר", "רב", "הלכה", "כר'", "אליעזר", "בן", "יעקב", "וכן", "אמר", "רב", "גידל", "אמר", "רב", "הלכה", "כרבי", "אליעזר", "בן", "יעקב"]

def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-yevamot-60a» then decide ((attribution4.drop 36).take 4 = ["כרבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem criterion (h g d : Prop) (q : test «rav-huna» «rav-giddel» «rav» h g d) (p : ¬d) :
    (participant «eliezer-ben-yaakov-yevamot-60a» = true) ∧
    (¬h ∧ ¬g ∧ ¬test «rav-huna» «rav-giddel» «rav» (¬h) g d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-giddel»,«rav»] at * <;> grind

theorem boundary (h g : Prop) :
    (participant «eliezer-ben-yaakov-yevamot-60a» = true) ∧
    ((¬test «rav-huna» «rav-giddel» «rav» h False False ∧ ¬test «rav-huna» «rav-giddel» «rav» False g False ↔ h ∧ g)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-giddel»,«rav»] at * <;> grind

end Talmud.ParallelHalakhaReports
