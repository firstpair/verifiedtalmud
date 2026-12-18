import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 4b:14-17. Rav invokes merit like Abraham’s and the next interpretation invokes receiving Torah like Moses.
MODEL: Treat the two examples as proposed exemptions each denied under the stated transgression. No transgression is ascribed to the figures used for comparison. Compare a hypothetical combined-merit exception.
-/
namespace Talmud.MeritAnalogyLimits
open Catalog

def test (v w : Person) (a b x : Prop) := v=«rav» ∧ w=«abraham» ∧ ((a → ¬x) ∧ (b → ¬x))

def attribution16 : List String := ["אלא", "אמרי", "דבי", "רבי", "שילא", "אפילו", "קיבל", "תורה", "כמשה", "רבינו", "דכתיב", "ביה", "(דברים", "לג,", "ב)", "מימינו", "אש", "דת", "למו", "לא", "ינקה", "מדינה", "של", "גיהנם"]
def attribution17 : List String := ["קשיא", "ליה", "לר'", "יוחנן", "האי", "יד", "ליד", "יד", "מיד", "מיבעיא", "ליה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-sheila» then decide ((attribution16.drop 2).take 3 = ["דבי", "רבי", "שילא"]) else
  if p = «moses» then decide ((attribution16.drop 8).take 2 = ["כמשה", "רבינו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution17.drop 3).take 1 = ["יוחנן"]) else
  false

theorem criterion (a b x : Prop) (h : test «rav» «abraham» a b x) (q : x) :
    (participant «rabbi-sheila» = true ∧
     participant «moses» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬a ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«abraham»] at * <;> grind

theorem boundary (a b : Prop) :
    (participant «rabbi-sheila» = true ∧
     participant «moses» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «rav» «abraham» a b False ∧ ¬test «rav» «abraham» a b (a ∧ b) ↔ a ∧ b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«abraham»] at * <;> grind

end Talmud.MeritAnalogyLimits
