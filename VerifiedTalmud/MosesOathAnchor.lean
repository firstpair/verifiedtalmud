import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 32a:24. Eleazar presents Moses contrasting the passing heavens and earth with the eternal guarantor of the oath.
MODEL: Test only the proposed dependence of the oath on the endurance of its guarantor, giving the finite alternative an unspecified endpoint.
-/
namespace Talmud.MosesOathAnchor
open Catalog

def test (v : Person) (speaker : Person) (eternal : Prop) (endTime now : Nat) := v=«rabbi-elazar-b-pedat» ∧ speaker=«moses» ∧ (eternal ∨ now<endTime)

def attribution24 : List String := ["(שמות", "לב,", "יג)", "זכור", "לאברהם", "ליצחק", "ולישראל", "עבדיך", "אשר", "נשבעת", "להם", "בך", "מאי", "בך", "אמר", "רבי", "אלעזר", "אמר", "משה", "לפני", "הקדוש", "ב\"ה", "רבונו", "של", "עולם", "אלמלא", "נשבעת", "להם", "בשמים", "ובארץ", "הייתי", "אומר", "כשם", "ששמים", "וארץ", "בטלים", "כך", "שבועתך", "בטלה", "ועכשיו", "שנשבעת", "להם", "בשמך", "הגדול", "מה", "שמך", "הגדול", "חי", "וקיים", "לעולם", "ולעולמי", "עולמים", "כך", "שבועתך", "קיימת", "לעולם", "ולעולמי", "עולמים:"]

def participant (p : Person) : Bool :=
  if p = «abraham» then decide ((attribution24.drop 4).take 1 = ["לאברהם"]) else
  if p = «isaac» then decide ((attribution24.drop 5).take 1 = ["ליצחק"]) else
  if p = «jacob» then decide ((attribution24.drop 6).take 1 = ["ולישראל"]) else
  false

theorem criterion (e t : Nat) :
    (participant «abraham» = true ∧
     participant «isaac» = true ∧
     participant «jacob» = true) ∧
    (test «rabbi-elazar-b-pedat» «moses» True e t ∧ ¬test «rabbi-elazar-b-pedat» «moses» False e t ↔ e≤t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-elazar-b-pedat»,«moses»] at * <;> grind

theorem boundary (b : Prop) (e : Nat) :
    (participant «abraham» = true ∧
     participant «isaac» = true ∧
     participant «jacob» = true) ∧
    ((∀ t, test «rabbi-elazar-b-pedat» «moses» b e t) ↔ b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [test] using h e
  · intro h t
    simp [test,h]

end Talmud.MosesOathAnchor
