import VerifiedTalmud.Catalog
/-! 5a:1. The numbers count the tribes and the court. Each tribe brings a bull and the court one more, thirteen for twelve tribes. Rabbi Shimon of the mishna is taken as bar Yoḥai. For idol worship each brings a bull and a goat, so thirteen bulls and thirteen goats, twice the count. -/
namespace Talmud.ThirteenBullsForTheTribes
open Catalog

def words : List String := ["רבי", "שמעון", "אומר", "י\"ג", "פרים", "ובעבודת", "כוכבים", "שלשה", "עשר", "פרים", "וי\"ג", "שעירים", "פר", "ושעיר", "לכל", "שבט", "ושבט", "פר", "ושעיר", "לב\"ד"]

abbrev bulls (tribes court : Nat) : Nat := tribes + court

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (t c : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["פר", "ושעיר", "לכל", "שבט", "ושבט"]) ∧
    (bulls t c = t + c ∧ bulls 12 1 = 13) := by
  refine ⟨by decide, ?_⟩
  unfold bulls
  omega

theorem consequence (t : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 5 = ["ובעבודת", "כוכבים", "שלשה", "עשר", "פרים"]) ∧
    (2 * bulls 12 1 = 26 ∧ 2 * bulls t 1 = 2 * t + 2) := by
  refine ⟨by decide, ?_⟩
  unfold bulls
  omega

end Talmud.ThirteenBullsForTheTribes
