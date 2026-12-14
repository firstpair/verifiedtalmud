import VerifiedTalmud.Catalog
/-! 26b:15. The first flag marks wrappings that are worn out, the second a corpse with no one to bury it. Mar Zutra permits this use for worn wrappings and a met mitzva only. The first flag marks worn wrappings, the second their use as a shroud. Mar Zutra calls that use their interment; wrappings still in use need no storing away. -/
namespace Talmud.WornWrappingsAsShrouds
open Catalog

def words : List String := ["אמר", "מר", "זוטרא", "מטפחות", "ספרים", "שבלו", "עושין", "אותן", "תכריכין", "למת", "מצוה", "וזו", "היא", "גניזתן"]

abbrev mayShroud (worn metMitzva : Bool) := worn && metMitzva
abbrev stored (worn shroud : Bool) := !worn || shroud

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 3 = ["אמר", "מר", "זוטרא"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 3).take 8 = ["מטפחות", "ספרים", "שבלו", "עושין", "אותן", "תכריכין", "למת", "מצוה"]) ∧
    (mayShroud true true = true ∧ mayShroud false m = false ∧ mayShroud w false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 11).take 3 = ["וזו", "היא", "גניזתן"]) ∧
    (stored true true = true ∧ stored true false = false ∧ stored false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WornWrappingsAsShrouds
