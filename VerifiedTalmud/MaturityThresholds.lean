import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 80a:6-8. Rabbi Eliezer combines the two schools’ eighteen and twenty year rules. Shmuel reports a retraction.
MODEL: Compare the cited age rules only before resolving retraction, with absence of signs held fixed. No medical conclusion.
-/
namespace Talmud.MaturityThresholds
open Catalog

def test (v : Person) (male : Bool) (age : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (if male then 20 else 18)≤age

def attribution6 : List String := ["רבי", "אליעזר", "אומר", "לא", "כי", "וכו':", "ורמינהו", "בן", "עשרים", "שנה", "ולא", "הביא", "שתי", "שערות", "יביאו", "ראיה", "שהוא", "בן", "עשרים", "והוא", "הסריס", "לא", "חולץ", "ולא", "מייבם", "בת", "עשרים", "ולא", "הביאה", "שתי", "שערות", "יביאו", "ראיה", "שהיא", "בת", "עשרים", "והיא", "האילונית", "לא", "חולצת", "ולא", "מתייבמת", "דברי", "בית", "הלל", "ובית", "שמאי", "אומרים", "זה", "וזה", "בני", "שמנה", "עשרה"]
def attribution8 : List String := ["אמר", "רמי", "בר", "דיקולי", "אמר", "שמואל", "חזר", "בו", "ר'", "אליעזר", "איבעיא", "להו", "מהי", "הדר", "ביה", "תא", "שמע", "דתניא", "רבי", "אליעזר", "אומר", "סריס", "חמה", "חולץ", "וחולצין", "לאשתו", "שכן", "במינן", "מתרפאין", "באלכסנדריא", "של", "מצרים"]

def participant (p : Person) : Bool :=
  if p = «hillel» then decide ((attribution6.drop 43).take 2 = ["בית", "הלל"]) else
  if p = «shammai» then decide ((attribution6.drop 45).take 2 = ["ובית", "שמאי"]) else
  if p = «rami-bar-dikkulei» then decide ((attribution8.drop 1).take 3 = ["רמי", "בר", "דיקולי"]) else
  if p = «shmuel-(amora)» then decide ((attribution8.drop 4).take 2 = ["אמר", "שמואל"]) else
  false

theorem window (a : Nat) :
    (participant «hillel» = true ∧
     participant «shammai» = true ∧
     participant «rami-bar-dikkulei» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (test «rabbi-eliezer-b-hyrcanus» false a ∧ ¬test «rabbi-eliezer-b-hyrcanus» true a ↔ a=18 ∨ a=19) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem shift (a b : Nat) :
    (participant «hillel» = true ∧
     participant «shammai» = true ∧
     participant «rami-bar-dikkulei» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((18-a=20-b ∧ ¬test «rabbi-eliezer-b-hyrcanus» false a) ↔ b=a+2 ∧ b<20) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.MaturityThresholds
