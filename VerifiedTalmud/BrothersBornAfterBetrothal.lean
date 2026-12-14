import VerifiedTalmud.Catalog
/-! 11a:3–4. The first flag marks brothers born after a living brother betrothed her, the second Rabbi Shimon’s view. For Rabbi Shimon they never coexisted with her first husband, so she needs ḥalitza from them. Rabbi Shimon is taken as Rabbi Shimon bar Yoḥai. The flag marks a union punishable by karet. Following Reish Lakish, karet applies, so the betrothal does not take effect at all. -/
namespace Talmud.BrothersBornAfterBetrothal
open Catalog

def paragraph3 : List String := ["אחין", "הילודים", "כמאן", "כר\"ש"]
def paragraph4 : List String := ["עמד", "אחד", "מן", "הנולדים", "וקדשה", "אין", "לה", "עליו", "כלום", "כמאן", "כר\"ל"]

def words : List String := paragraph3 ++ paragraph4
abbrev requiresHalitza (bornAfter shimonView : Bool) := bornAfter && shimonView
abbrev betrothalTakes (karet : Bool) := !karet

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["כר\"ש"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 1 = ["כר\"ל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["אחין", "הילודים", "כמאן", "כר\"ש"]) ∧
    (requiresHalitza true true = true ∧ requiresHalitza false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 4 = ["אין", "לה", "עליו", "כלום"]) ∧
    (betrothalTakes true = false ∧ betrothalTakes false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrothersBornAfterBetrothal
