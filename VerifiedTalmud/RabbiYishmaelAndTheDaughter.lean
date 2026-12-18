import VerifiedTalmud.Catalog
/-! 51b:23. At 51b:22 Rabbi Yishmael needs “and the daughter” for daughters; the flags say whether the case is a daughter and whether an extra verse is available. With the extra term the daughter is covered; 52a:1 asks what he derives from the remaining phrase. -/
namespace Talmud.RabbiYishmaelAndTheDaughter
open Catalog

def words : List String := ["ורבי", "ישמעאל"]

def context51bp22 : List String := ["ור'", "ישמעאל", "אי", "מההיא", "הוה", "אמינא", "ה\"מ", "אינהו", "אבל", "בנותיהן", "לא", "קמ\"ל"]
abbrev covered2380 (daughter extraVerse : Bool) : Bool := !daughter || extraVerse
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context51bp22.drop 0).take 2 = ["ור'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 2 = ["ורבי", "ישמעאל"]) ∧
    (covered2380 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 1).take 1 = ["ישמעאל"]) ∧
    (covered2380 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYishmaelAndTheDaughter
