import VerifiedTalmud.Catalog
/-! 26a:1–2. The first flag marks that the source is consecrated for Temple maintenance, the second that the target is. One derives Temple-maintenance property from Temple-maintenance property, not from things consecrated for the altar. Here the flags mark whether the source and the target are gifts to the priests. Rabbi Shimon derives a gift to the priests only from a gift to the priests, and a consecrated house is not one. Rabbi Shimon, disputing Rabbi Yehuda in this baraita, is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.DeriveLikeFromLike
open Catalog

def paragraph1 : List String := ["מקדשי", "בדק", "הבית", "ואין", "דנין", "קדשי", "בדק", "הבית", "מקדשי", "מזבח"]
def paragraph2 : List String := ["ורבי", "שמעון", "נמי", "נילף", "ממקדיש", "בית", "דנין", "דבר", "שמתנה", "לכהנים", "מדבר", "שמתנה", "לכהנים", "ואין", "דנין", "דבר", "שמתנה", "לכהנים", "מדבר", "שאינו", "מתנה", "לכהנים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev canDerive (sourceKind targetKind : Bool) : Bool := sourceKind == targetKind

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 3 = ["ורבי", "שמעון", "נמי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 7 = ["ואין", "דנין", "קדשי", "בדק", "הבית", "מקדשי", "מזבח"]) ∧
    (canDerive true true = true ∧ canDerive false true = false ∧ canDerive x x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (g : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 7 = ["דנין", "דבר", "שמתנה", "לכהנים", "מדבר", "שמתנה", "לכהנים"]) ∧
    (canDerive false true = false ∧ canDerive true true = true ∧ canDerive g false = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.DeriveLikeFromLike
