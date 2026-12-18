import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 48b:6. Rabbi Eliezer names a basket and Rabbi Yehoshua an oven as combining separate loaves for hallah.
MODEL: Compare the two stated routes only. Two positive batches are individually below the threshold t. The relevant common container must bring them to t together.
-/
namespace Talmud.BasketOvenCombination
open Catalog

def test (v : Person) (b o : Prop) (x y t : Nat) := 0<x ∧ 0<y ∧ x<t ∧ y<t ∧ t≤x+y ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ b ∨ v=«rabbi-yehoshua-b-hananyah» ∧ o)

def attribution6 : List String := ["תניא", "ר'", "אליעזר", "אומר", "הסל", "מצרפן", "ר'", "יהושע", "אומר", "תנור", "מצרפן", "רבן", "שמעון", "בן", "גמליאל", "אומר", "ככרות", "של", "בבל", "שנושכות", "זו", "מזו", "מצטרפות:"]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution6.drop 11).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem criterion (b o : Prop) (x y t : Nat) (h : test «rabbi-eliezer-b-hyrcanus» b o x y t) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((test «rabbi-yehoshua-b-hananyah» b o x y t ↔ o) ∧ t-x≤y) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (x y t k : Nat) (h : test «rabbi-eliezer-b-hyrcanus» True False x y t) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (test «rabbi-eliezer-b-hyrcanus» True False x (y-k) t ↔ k≤x+y-t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> omega

end Talmud.BasketOvenCombination
