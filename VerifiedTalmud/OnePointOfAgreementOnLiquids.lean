import VerifiedTalmud.Catalog
/-! 16a:5–6. The two issues are impurity of the liquid itself and transmission to another item. True denotes agreement. Take the objection as requiring at least two points of agreement. The text leaves the difficulty standing. -/
namespace Talmud.OnePointOfAgreementOnLiquids
open Catalog

def paragraph5 : List String := ["אמר", "ר\"נ", "בר", "יצחק", "אחדא"]
def paragraph6 : List String := ["והא", "כדבריו", "קאמר", "דנפישי", "ועוד", "והא", "וכן", "קתני", "קשיא"]

def words : List String := paragraph5 ++ paragraph6
abbrev count (selfImpurity transmission : Bool) := selfImpurity.toNat + transmission.toNat

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 4 = ["אמר", "ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 4).take 1 = ["אחדא"]) ∧
    (count s true = 1 ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 4 = ["והא", "כדבריו", "קאמר", "דנפישי"] ∧
     (words.drop 9).take 5 = ["ועוד", "והא", "וכן", "קתני", "קשיא"]) ∧
    (¬ (count s t = 1 ∧ 2 ≤ count s t)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.OnePointOfAgreementOnLiquids
