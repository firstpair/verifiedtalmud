import VerifiedTalmud.Catalog
/-! 86a:20. The passage applies the stated liability to the final witnesses when discredited as conspiring witnesses. The predicate tracks the scope of the concession alone. The argument distinguishes the first witnesses and ends just as it introduces their possible answer. The predicate gives no ruling about them. -/
namespace Talmud.HizkiyyaOnTheFinalWitnesses
open Catalog

def words : List String := ["ומודה", "חזקיה", "בעדים", "האחרונים", "של", "בן", "סורר", "ומורה", "שהוזמו", "שנהרגין", "מתוך", "שיכולים", "לומר", "הראשונים"]

abbrev concession (lastPair exposed : Bool) := lastPair && exposed

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 1).take 1 = ["חזקיה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 4 = ["ומודה", "חזקיה", "בעדים", "האחרונים"] ∧
     (words.drop 8).take 2 = ["שהוזמו", "שנהרגין"]) ∧
    (concession true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 10).take 4 = ["מתוך", "שיכולים", "לומר", "הראשונים"]) ∧
    (concession false true = false ∧ words.getLast? = some "הראשונים") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HizkiyyaOnTheFinalWitnesses
