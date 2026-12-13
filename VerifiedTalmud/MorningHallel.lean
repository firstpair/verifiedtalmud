import VerifiedTalmud.Catalog
/-! Pesachim 117a:19. SOURCE: three consecutive responses to the question
of Hallel's occasion. MODEL: record the named opponent in each attribution.
The shared opening words are deliberately kept separate from the occasion. -/
namespace Talmud.MorningHallel
open Catalog

def episode (p q : Person) :=
  (p,q) ∈ [(«rabbi-elazar-hamodai»,«sisera»),(«rabbi-elazar-b-azaryah»,«sennacherib»),(«rabbi-akiva»,«nebuchadnezzar»)]

def voices (q p : Person) :=
  (q = «sisera» ∧ (p = «deborah» ∨ p = «barak»)) ∨ (q = «sennacherib» ∧ p = «hezekiah») ∨
  (q = «nebuchadnezzar» ∧ p = «chananiah-mishael-and-azariah»)

theorem distinct (a b x : Person) (h : episode a x) (k : episode b x) : a = b := by
  simp [episode] at h k
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases k with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;> first | rfl | revert e; decide

theorem paired : episode «rabbi-elazar-hamodai» «sisera» ∧ voices «sisera» «deborah» ∧ voices «sisera» «barak» ∧ «deborah» ≠ «barak» := by
  unfold episode voices
  decide

theorem noUniqueVoice : ¬∀ x a b, voices x a → voices x b → a = b :=
  fun h => paired.2.2.2 (h _ _ _ paired.2.1 paired.2.2.1)

theorem otherReports : episode «rabbi-elazar-b-azaryah» «sennacherib» ∧ voices «sennacherib» «hezekiah» ∧
    episode «rabbi-akiva» «nebuchadnezzar» ∧ voices «nebuchadnezzar» «chananiah-mishael-and-azariah» := by
  unfold episode voices
  decide

end Talmud.MorningHallel
