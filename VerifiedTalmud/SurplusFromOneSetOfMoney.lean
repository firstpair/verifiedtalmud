import VerifiedTalmud.Catalog
/-! 23b:16. The flags mark Rabbi Shimon’s view and that the surplus comes from a single set of money. The inference is that on his view surplus sin-offering money goes to communal gift offerings; without his view the model sends nothing there. Rabbi Shimon, a Tanna disputing Rabbi Yehuda, is taken as Rabbi Shimon bar Yoḥai. One might have thought Rabbi Shimon assigns the surplus to gift offerings only when it comes from one set of money; the model encodes that supposed limitation, under which money from two sets would not go there, the case Rabbi Ami needed to teach. -/
namespace Talmud.SurplusFromOneSetOfMoney
open Catalog

def words : List String := ["אלמא", "אית", "ליה", "נדבה", "לרבי", "שמעון", "איצטריך", "סלקא", "דעתך", "אמינא", "כי", "אית", "ליה", "נדבה", "לר\"ש", "בחד", "סידרא"]

abbrev toGiftOfferings (rShimonsView fromOneSet : Bool) : Bool := rShimonsView && fromOneSet

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 3 = ["לרבי", "שמעון", "איצטריך"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["אלמא", "אית", "ליה", "נדבה", "לרבי", "שמעון"]) ∧
    (toGiftOfferings true true = true ∧ toGiftOfferings false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 2 = ["בחד", "סידרא"]) ∧
    (toGiftOfferings true false = false ∧ toGiftOfferings v true = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SurplusFromOneSetOfMoney
