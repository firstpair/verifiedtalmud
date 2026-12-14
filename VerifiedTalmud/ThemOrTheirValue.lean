import VerifiedTalmud.Catalog
/-! 65b:1. One each for Rav Ḥama, Rabbi Elazar and Rabbi Yannai. Rabbi Elazar is not linked to a catalog entry. The first flag marks payment in kind; the result is the same either way. -/
namespace Talmud.ThemOrTheirValue
open Catalog

def words : List String := ["והלכתא", "כרב", "חמא", "והלכתא", "כרבי", "אלעזר", "והלכתא", "כרבי", "ינאי", "דאמר", "מה", "לי", "הן", "ומה", "לי", "דמיהן:"]

abbrev mayTake (inKind allowed : Bool) : Bool := (inKind && allowed) || (!inKind && allowed)

def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((words.drop 1).take 2 = ["כרב", "חמא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 7).take 3 = ["כרבי", "ינאי", "דאמר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-hama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 9 = ["והלכתא", "כרב", "חמא", "והלכתא", "כרבי", "אלעזר", "והלכתא", "כרבי", "ינאי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rav-hama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 10).take 6 = ["מה", "לי", "הן", "ומה", "לי", "דמיהן:"]) ∧
    (mayTake true a = mayTake false a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThemOrTheirValue
