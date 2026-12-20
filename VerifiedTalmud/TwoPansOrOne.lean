import VerifiedTalmud.Catalog
/-! 44b:9, 44b:10. Model the wear on the gold pan as a common carrying cost plus a nonnegative increment for scooping. The text supplies the economy rationale and leaves the size of that increment open. Count only intermediate transfers. For a positive effort per transfer this saves work even when scooping with gold increases wear. -/
namespace Talmud.TwoPansOrOne
open Catalog

def paragraph9 : List String := ["בכל", "יום", "היה", "חותה", "בשל", "כסף", "וכו'", "מ\"ט", "התורה", "חסה", "על", "ממונן", "של", "ישראל"]
def paragraph10 : List String := ["והיום", "חותה", "בשל", "זהב", "ובה", "היה", "מכניס", "מ\"ט", "משום", "חולשא", "דכ\"ג"]
def words : List String := paragraph9 ++ paragraph10

def wear (directGold : Bool) (ordinary scraping : Nat) :=
  ordinary + if directGold then scraping else 0
def transfers (directGold : Bool) : Nat := if directGold then 0 else 1

theorem savingGold (c s : Nat) :
    ((words.drop 3).take 3 = ["חותה", "בשל", "כסף"] ∧
     (words.drop 8).take 6 = ["התורה", "חסה", "על", "ממונן", "של", "ישראל"]) ∧
    (wear true c s - wear false c s = s ∧ (wear false c s < wear true c s ↔ 0 < s)) := by
  refine ⟨by decide, ?_⟩
  simp [wear] <;> omega

theorem savingEffort (work c s : Nat) :
    ((words.drop 15).take 6 = ["חותה", "בשל", "זהב", "ובה", "היה", "מכניס"] ∧
     (words.drop 22).take 3 = ["משום", "חולשא", "דכ\"ג"]) ∧
    (0 < work → transfers true * work < transfers false * work ∧ wear false c s ≤ wear true c s) := by
  refine ⟨by decide, ?_⟩
  simp [transfers, wear] <;> omega

end Talmud.TwoPansOrOne
