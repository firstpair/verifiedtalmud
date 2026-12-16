import VerifiedTalmud.Catalog
/-! 22a:4. The homily applies the negative phrase to punishment for those who hate Him. The second class comprises the wholly righteous, whose reward is deferred in the exposition. -/
namespace Talmud.IlaOnTheTimingOfRecompense
open Catalog

def words : List String := ["לא", "יאחר", "לשונאו", "א\"ר", "אילא", "לשונאיו", "הוא", "דלא", "יאחר", "אבל", "יאחר", "לצדיקים", "גמורים"]

abbrev delayed412 (righteous : Bool) := if righteous then ("reward",true) else ("punishment",false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 3).take 2 = ["א\"ר", "אילא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 0).take 3 = ["לא", "יאחר", "לשונאו"] ∧
     (words.drop 5).take 4 = ["לשונאיו", "הוא", "דלא", "יאחר"]) ∧
    (delayed412 false = ("punishment",false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 9).take 4 = ["אבל", "יאחר", "לצדיקים", "גמורים"]) ∧
    ((delayed412 r).2 = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.IlaOnTheTimingOfRecompense
