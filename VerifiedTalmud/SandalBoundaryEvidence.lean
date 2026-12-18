import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 60b:7-8. Rabbi Yohanan is aligned with Rabbi Nehorai’s five and seven examples.
MODEL: Assume an inclusive monotone threshold in whole units solely to test what these examples determine. No assignment of the unresolved six case from other passages.
-/
namespace Talmud.SandalBoundaryEvidence
open Catalog

def test (v w : Person) (k : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-nehorai» ∧ (5≤k ∧ ¬7≤k)

def attribution7 : List String := ["בשלמא", "לרבי", "חנינא", "הוא", "דאמר", "כרבי", "נתן", "אלא", "רבי", "יוחנן", "דאמר", "כמאן", "הוא", "דאמר", "כר'", "נהוראי", "דתניא", "ר'", "נהוראי", "אומר", "ה'", "מותר", "ושבע", "אסור"]
def attribution8 : List String := ["א\"ל", "איפה", "לרבה", "בר", "בר", "חנה", "אתון", "תלמידי", "רבי", "יוחנן", "עבידו", "כר'", "יוחנן", "אנן", "נעביד", "כרבי", "חנינא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution7.drop 1).take 2 = ["לרבי", "חנינא"]) else
  if p = «rabbi-natan-habavli» then decide ((attribution7.drop 5).take 2 = ["כרבי", "נתן"]) else
  if p = «ifa-on-studded-sandals» then decide ((attribution8.drop 1).take 1 = ["איפה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution8.drop 2).take 4 = ["לרבה", "בר", "בר", "חנה"]) else
  false

theorem criterion (k : Nat) (h : test «rabbi-yochanan-b-napacha» «rabbi-nehorai» k) :
    (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-natan-habavli» = true ∧
     participant «ifa-on-studded-sandals» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (k=5 ∨ k=6) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-nehorai»] at * <;> omega

theorem boundary (k i n : Nat) (h : test «rabbi-yochanan-b-napacha» «rabbi-nehorai» k) (q : test «rabbi-yochanan-b-napacha» «rabbi-nehorai» i) (d : k<i) :
    (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-natan-habavli» = true ∧
     participant «ifa-on-studded-sandals» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (k=5 ∧ i=6 ∧ ((k<n ∧ n≤i) ↔ n=6)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-nehorai»] at * <;> omega

end Talmud.SandalBoundaryEvidence
