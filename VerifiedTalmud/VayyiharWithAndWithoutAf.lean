import VerifiedTalmud.Catalog
/-! 35a:20. Rabbi Elazar’s reading of David’s reaction is challenged by the same verb in the preceding verse. Restrict the test to these two occurrences. There refers to II Samuel 6:7 with af, here to David in 6:8 without it. A classifier given just the shared verb cannot reproduce both results. -/
namespace Talmud.VayyiharWithAndWithoutAf
open Catalog

def words : List String := ["אלא", "מעתה", "כל", "היכא", "דכתיב", "ויחר", "ה\"נ", "התם", "כתיב", "אף", "הכא", "לא", "כתיב", "אף"]

abbrev face902 (vayyihar af : Bool) := vayyihar && !af

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 10).take 4 = ["הכא", "לא", "כתיב", "אף"]) else
  false

theorem textualCase (af : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 0).take 7 = ["אלא", "מעתה", "כל", "היכא", "דכתיב", "ויחר", "ה\"נ"]) ∧
    (face902 true af = true ↔ af = false) := by
  refine ⟨by decide, ?_⟩
  cases af <;> decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     (words.drop 7).take 7 = ["התם", "כתיב", "אף", "הכא", "לא", "כתיב", "אף"]) ∧
    (¬ ∃ f : Bool → Bool, f true = face902 true true ∧ f true = face902 true false) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h,k⟩
  exact Bool.noConfusion (show false = true from h.symm.trans k)

end Talmud.VayyiharWithAndWithoutAf
