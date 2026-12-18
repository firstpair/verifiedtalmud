import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JudahEvidence
open Catalog
set_option autoImplicit false

/- Formalize the contents of the cited testimony, not a causal claim.
   The family roles follow the two quotations in the argument. -/
def evidence (speaker father wife a b : Person) (loss : Person → Person → Prop) :=
  speaker = «rabbi-shmuel-b-nahmani» ∧ father = «judah» ∧ wife = «judahs-wife» ∧
  a = «er-(firstborn-son-of-judah)» ∧ b = «onan» ∧
  loss father wife ∧ loss father a ∧ loss father b

def attribution7 : List String := ["רבי", "אלעזר", "אומר", "אף", "מורידין", "אותו", "מגדולתו", "דכתיב", "(בראשית", "לח,", "א)", "ויהי", "בעת", "ההיא", "וירד", "יהודה"]
def attribution8 : List String := ["רבי", "שמואל", "בר", "נחמני", "אמר", "אף", "קובר", "אשתו", "ובניו", "דכתיב", "(בראשית", "לח,", "יב)", "ותמת", "בת", "שוע", "אשת", "יהודה", "וגו'", "וכתיב", "וימת", "ער", "ואונן"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution7.drop 0).take 2 = ["רבי", "אלעזר"]) else
  if p = «shua» then decide ((attribution8.drop 15).take 1 = ["שוע"]) else
  false

theorem no_two (loss : Person → Person → Prop)
    (h : evidence «rabbi-shmuel-b-nahmani» «judah» «judahs-wife»
      «er-(firstborn-son-of-judah)» «onan» loss) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «shua» = true) ∧
    (¬∃ x y, ∀ z, loss «judah» z → z = x ∨ z = y) := by
  refine ⟨by decide, ?_⟩
  have a : «judahs-wife» ≠ «er-(firstborn-son-of-judah)» := by decide
  have b : «judahs-wife» ≠ «onan» := by decide
  have c : «er-(firstborn-son-of-judah)» ≠ «onan» := by decide
  rintro ⟨x,y,hxy⟩
  unfold evidence at h
  grind

theorem lower_bound_only (other : Person)
    (hw : other ≠ «judahs-wife») (ha : other ≠ «er-(firstborn-son-of-judah)»)
    (hb : other ≠ «onan») :
    (participant «shua» = true) ∧
    (∃ f g, evidence «rabbi-shmuel-b-nahmani» «judah» «judahs-wife»
        «er-(firstborn-son-of-judah)» «onan» f ∧
      evidence «rabbi-shmuel-b-nahmani» «judah» «judahs-wife»
        «er-(firstborn-son-of-judah)» «onan» g ∧
      ¬f «judah» other ∧ g «judah» other) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun p q => p = «judah» ∧ (q = «judahs-wife» ∨
      q = «er-(firstborn-son-of-judah)» ∨ q = «onan»),
    fun p _ => p = «judah»,by simp [evidence,hw,ha,hb]⟩

theorem no_universal (other : Person) (h : other ≠ «judah») :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «shua» = true) ∧
    (∃ loss, evidence «rabbi-shmuel-b-nahmani» «judah» «judahs-wife»
      «er-(firstborn-son-of-judah)» «onan» loss ∧ ¬∃ x, loss other x) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun p _ => p = «judah»,by simp [evidence,h]⟩

end Talmud.JudahEvidence
