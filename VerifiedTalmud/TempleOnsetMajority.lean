import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 29a:10. Yoḥanan would mark the tenth because the larger loss fell then. The Sages prioritize the ninth as onset.
MODEL: Divide the observed loss into two positive consecutive daily portions. Test strict majority only and leave ties without a majority date.
-/
namespace Talmud.TempleOnsetMajority
open Catalog

def test (v : Person) (onset : Prop) (ninth tenth date : Nat) := v=«rabbi-yochanan-b-napacha» ∧ 0<ninth ∧ 0<tenth ∧ ((onset ∨ tenth<ninth) ∧ date=9 ∨ ¬onset ∧ ninth<tenth ∧ date=10)

def attribution10 : List String := ["ותשיעי", "סמוך", "לחשכה", "הציתו", "בו", "את", "האור", "והיה", "דולק", "והולך", "כל", "היום", "כולו", "שנאמר", "(ירמיהו", "ו,", "ד)", "אוי", "לנו", "כי", "פנה", "היום", "כי", "ינטו", "צללי", "ערב", "והיינו", "דאמר", "רבי", "יוחנן", "אלמלי", "הייתי", "באותו", "הדור", "לא", "קבעתיו", "אלא", "בעשירי", "מפני", "שרובו", "של", "היכל", "בו", "נשרף", "ורבנן", "אתחלתא", "דפורענותא", "עדיפא"]

def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((attribution10.drop 14).take 3 = ["(ירמיהו", "ו,", "ד)"]) else
  false

theorem criterion (n t : Nat) :
    (participant «jeremiah» = true) ∧
    (test «rabbi-yochanan-b-napacha» True n t 9 ∧ test «rabbi-yochanan-b-napacha» False n t 10 ↔ 0<n ∧ 2*n<n+t) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n t k : Nat) (_h : test «rabbi-yochanan-b-napacha» False n t 10) (_p : k<t) :
    (participant «jeremiah» = true) ∧
    (test «rabbi-yochanan-b-napacha» False (n+k) (t-k) 9 ↔ t-n<2*k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.TempleOnsetMajority
