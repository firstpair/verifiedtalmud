import VerifiedTalmud.Catalog
/-! 54b:12. The first flag marks that the woman herself imparts impurity, the second that the verse (Leviticus 15:33) links her discharge to her. Both together make the blood impure like her. Ḥizkiya here is the Amora hizkiyah-b-hiyya. Ḥizkiya (derivation 1) reads “her that is sick” as her discharge, impure like her. -/
namespace Talmud.HerBloodLikeHerself
open Catalog

def words : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "חזקיה", "דאמר", "קרא", "(ויקרא", "טו,", "לג)", "והדוה", "בנדתה", "מדוה", "כמותה", "מה", "היא", "מטמאה", "אף", "מדוה", "מטמאה"]

abbrev byAnalogy (baseImpure linkedByVerse : Bool) : Bool := baseImpure && linkedByVerse
abbrev derivedBy (p : Person) : Nat := if p = «hizkiyah-b-hiyya» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 4).take 2 = ["אמר", "חזקיה"]) else
  false

theorem textualCase (b l : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 13).take 8 = ["מדוה", "כמותה", "מה", "היא", "מטמאה", "אף", "מדוה", "מטמאה"]) ∧
    (byAnalogy b l = true ↔ (b = true ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 11).take 2 = ["והדוה", "בנדתה"]) ∧
    (derivedBy «hizkiyah-b-hiyya» = 1 ∧ byAnalogy true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HerBloodLikeHerself
