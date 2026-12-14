import VerifiedTalmud.Catalog
/-! 15a:12–13. Count distinct signatures covered by each route, assuming disjoint coverage of exactly two signatures and a complete account of the writing. Two witnesses to one signature still cover only one. Start with one signature covered by each route. Count additional previously uncovered signatures within each route, allowing overlap between routes. -/
namespace Talmud.HisdaMixedAuthentication
open Catalog

def paragraph12 : List String := ["בפני", "נכתב", "כולו", "ובפני", "נחתם", "חציו", "פסול:", "אמר", "רב", "חסדא", "ואפילו", "שנים", "מעידים", "על", "חתימת", "יד", "שני", "פסול", "מאי", "טעמא"]
def paragraph13 : List String := ["או", "כולו", "בקיום", "הגט", "או", "כולו", "בתקנת", "חכמים"]

def words : List String := paragraph12 ++ paragraph13
abbrev accepted (ordinary declaration : Nat) := decide (2 ≤ ordinary ∨ 2 ≤ declaration)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 9).take 1 = ["חסדא"]) else
  false

theorem textualCase (o d : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 11 = ["אמר", "רב", "חסדא", "ואפילו", "שנים", "מעידים", "על", "חתימת", "יד", "שני", "פסול"]) ∧
    (o + d = 2 → (accepted o d = false ↔ o = 1 ∧ d = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [accepted] <;> omega

theorem consequence (x y : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 20).take 8 = ["או", "כולו", "בקיום", "הגט", "או", "כולו", "בתקנת", "חכמים"]) ∧
    (accepted (1 + x) (1 + y) = true ↔ 0 < x + y) := by
  refine ⟨by decide, ?_⟩
  simp [accepted] <;> omega

end Talmud.HisdaMixedAuthentication
