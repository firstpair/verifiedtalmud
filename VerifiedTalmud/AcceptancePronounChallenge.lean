import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 45b:3-5. Rav Pappa’s exclusion by a pronoun encounters a parallel verse, and Rav Ashi turns to acceptance itself.
MODEL: Compare a pronoun-based inference to one requiring the particular acceptance context. Encode exclusion by this reasoning alone, without deciding the parallel case independently.
-/
namespace Talmud.AcceptancePronounChallenge
open Catalog

def test (v : Person) (p a : Prop) := v=«rav-pappa» ∧ p ∨ v=«rav-ashi» ∧ a

def attribution3 : List String := ["אמר", "להו", "רב", "פפא", "אפי'", "תימא", "רבי", "יוסי", "שאני", "התם", "דאמר", "קרא", "להם", "להם", "ולא", "לעובדי", "כוכבים"]
def attribution4 : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "נתן", "לרב", "פפא", "אלא", "מעתה", "(ויקרא", "כב,", "ב)", "אשר", "הם", "מקדישים", "ה\"נ", "הם", "ולא", "עובדי", "כוכבים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution3.drop 4).take 4 = ["אפי'", "תימא", "רבי", "יוסי"]) else
  if p = «rav-huna-b-rav-natan» then decide ((attribution4.drop 2).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  false

theorem criterion (p a : Prop) :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rav-huna-b-rav-natan» = true) ∧
    (test «rav-pappa» p a ∧ ¬test «rav-ashi» p a ↔ p ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

theorem boundary (p a : Prop) (q : test «rav-pappa» p a) (h : test «rav-ashi» p a) :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rav-huna-b-rav-natan» = true) ∧
    (test «rav-pappa» p False ∧ test «rav-ashi» False a ∧ ¬test «rav-ashi» p False) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

end Talmud.AcceptancePronounChallenge
