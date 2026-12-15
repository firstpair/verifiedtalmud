import VerifiedTalmud.Catalog
/-! 13a:11. The first tanna intercalates when the season before the Festival lacks most of the month (Sanhedrin 12b–13a). Taking Tishrei as thirty days, “most of the month” means more than fifteen days, which is exactly Rabbi Shimon’s “even sixteen”. Rabbi Shimon of the baraita (ר"ש) is taken to be Rabbi Shimon bar Yoḥai. Even when the season before the Festival lacks sixteen days of Tishrei the year is intercalated; a shortfall under sixteen days does not suffice. -/
namespace Talmud.SixteenDaysIsMostOfTishrei
open Catalog

def words : List String := ["ר\"ש", "אומר", "אף", "ששה", "עשר", "לפני", "החג", "מעברין", "היינו", "תנא", "קמא"]

abbrev intercalatesShimon (d : Nat) : Prop := 16 ≤ d
abbrev intercalatesFirst (d : Nat) : Prop := 30 < 2 * d

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 3 = ["היינו", "תנא", "קמא"]) ∧
    (intercalatesShimon d ↔ intercalatesFirst d) := by
  refine ⟨by decide, ?_⟩
  unfold intercalatesShimon intercalatesFirst
  omega

theorem consequence (d : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 6 = ["אף", "ששה", "עשר", "לפני", "החג", "מעברין"]) ∧
    (d < 16 → ¬ intercalatesShimon d ∧ intercalatesShimon 16) := by
  refine ⟨by decide, ?_⟩
  unfold intercalatesShimon
  omega

end Talmud.SixteenDaysIsMostOfTishrei
