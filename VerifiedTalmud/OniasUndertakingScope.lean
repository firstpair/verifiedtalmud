import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 109a:4-7. Rabbi Shimon denies formation of the qualified vow while the alternative account distinguishes responsibility.
MODEL: For an offering commitment compare liability after performance outside the Temple with the existence of the original obligation. A switch selects Rabbi Shimon’s view over the limitation of responsibility.
-/
namespace Talmud.OniasUndertakingScope
open Catalog

def test (v : Person) (q s o r : Prop) := v=«shimon-bar-yochai» ∧ ((o ↔ ¬s ∨ ¬q) ∧ (r ↔ o ∧ ¬q))

def attribution4 : List String := ["מתני׳", "הרי", "עלי", "עולה", "יקריבנה", "במקדש", "ואם", "הקריבה", "בבית", "חוניו", "לא", "יצא", "הרי", "עלי", "עולה", "שאקריבנה", "בבית", "חוניו", "יקריבנה", "במקדש", "ואם", "הקריבה", "בבית", "חוניו", "יצא", "רבי", "שמעון", "אומר", "אין", "זו", "עולה"]
def attribution7 : List String := ["אמר", "רב", "המנונא", "נעשה", "כאומר", "הרי", "עלי", "עולה", "על", "מנת", "שלא", "אתחייב", "באחריותה"]

def participant (p : Person) : Bool :=
  if p = «חוניו» then decide ((attribution4.drop 7).take 4 = ["הקריבה", "בבית", "חוניו", "לא"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution7.drop 1).take 2 = ["רב", "המנונא"]) else
  false

theorem criterion (q o r : Prop) :
    (participant «חוניו» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (test «shimon-bar-yochai» q True o r ∧ test «shimon-bar-yochai» q False o r ↔ ¬q ∧ o ∧ r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (q s o r : Prop) (h : test «shimon-bar-yochai» q s o r) :
    (participant «חוניו» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((o ∧ ¬r ↔ q ∧ ¬s) ∧ (¬o → ¬r)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.OniasUndertakingScope
