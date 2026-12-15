import VerifiedTalmud.Catalog
/-! 66a:9–10. The first flag marks the vow, the second that its stated reason is false. Rabbi Abba reads the mishna as saying “moreover, it is good”: aged wine is good for the intestines. Yes: kuferi onions are good for the heart, so the reason is false and the vow is dissolved; a vow whose reason holds stands. -/
namespace Talmud.WineAndOnionsAreGoodAfterAll
open Catalog

def paragraph9 : List String := ["קונם", "יין", "שאני", "טועם", "וכו'", "ותיפוק", "ליה", "דאין", "רע", "אמר", "ר'", "אבא", "ועוד", "יפה", "קתני"]
def paragraph10 : List String := ["קונם", "בצל", "שאני", "טועם", "שהבצל", "וכו'", "ותיפוק", "ליה", "דאין", "רע", "אמר", "ר'", "אבא", "ועוד", "יפה", "קתני"]

def words : List String := paragraph9 ++ paragraph10
abbrev dissolved (vowed reasonFalse : Bool) : Bool := vowed && reasonFalse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 10).take 2 = ["ר'", "אבא"]) else
  false

theorem textualCase (v r : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 4 = ["קונם", "יין", "שאני", "טועם"]) ∧
    (dissolved v r = true ↔ v = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 15).take 4 = ["קונם", "בצל", "שאני", "טועם"]) ∧
    (dissolved true true = true ∧ dissolved true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineAndOnionsAreGoodAfterAll
