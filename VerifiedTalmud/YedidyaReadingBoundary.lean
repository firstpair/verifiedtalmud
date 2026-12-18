import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 117a:1-3. Rabbi Yohanan’s reported group includes Yedidya as one word, but Rav divides it while treating Kesya as one.
MODEL: Compare those two names only. Count written units rather than deciding sanctity by arithmetic. Leave Rav Hisda’s Merhavya open.
-/
namespace Talmud.YedidyaReadingBoundary
open Catalog

def test (v : Person) (k y : Nat) := k=1 ∧ (v=«rabbi-yochanan-b-napacha» ∧ y=1 ∨ v=«rav» ∧ y=2)

def attribution1 : List String := ["א\"ר", "חסדא", "א\"ר", "יוחנן", "הללויה", "וכסיה", "וידידיה", "אחת", "הן", "רב", "אמר", "כסיה", "ומרחביה", "אחת", "הן", "רבה", "אמר", "מרחביה", "בלבד"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution1.drop 1).take 1 = ["חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution1.drop 15).take 1 = ["רבה"]) else
  false

theorem criterion (k y a b : Nat) (q : test «rabbi-yochanan-b-napacha» k y) (h : test «rav» a b) :
    (participant «rav-chisda» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    (a=k ∧ b>y ∧ a+b=k+y+1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

theorem boundary (k y : Nat) :
    (participant «rav-chisda» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    (test «rabbi-yochanan-b-napacha» k y ∨ test «rav» k y ↔ k=1 ∧ 2≤k+y ∧ k+y≤3) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

end Talmud.YedidyaReadingBoundary
