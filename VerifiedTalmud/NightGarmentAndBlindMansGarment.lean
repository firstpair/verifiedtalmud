import VerifiedTalmud.Catalog
/-! 43a:19–21. The flags mark a garment for the night and a garment that others can see. “That you may see it” excludes a night garment, so the mitzva is time-bound and women are exempt. ר"ש in the baraita is taken as Rabbi Shimon bar Yoḥai. A blind man’s garment is seen by others; a night garment is not seen even by others. -/
namespace Talmud.NightGarmentAndBlindMansGarment
open Catalog

def paragraph19 : List String := ["ר\"ש", "פוטר", "בנשים", "מאי", "טעמא", "דר\"ש", "דתניא", "(במדבר", "טו,", "לט)", "וראיתם", "אותו", "פרט", "לכסות", "לילה"]
def paragraph20 : List String := ["אתה", "אומר", "פרט", "לכסות", "לילה", "או", "אינו", "אלא", "פרט", "לכסות", "סומא", "כשהוא", "אומר", "(דברים", "כב,", "יב)", "אשר", "תכסה", "בה", "הרי", "כסות", "סומא", "אמור", "הא", "מה", "אני", "מקיים", "וראיתם", "אותו", "פרט", "לכסות", "לילה"]
def paragraph21 : List String := ["ומה", "ראית", "לרבות", "כסות", "סומא", "ולהוציא", "כסות", "לילה", "מרבה", "אני", "כסות", "סומא", "שישנה", "בראיה", "אצל", "אחרים", "ומוציא", "אני", "כסות", "לילה", "שאינה", "בראיה", "אצל", "אחרים"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev tzitzitApplies (night seenByOthers : Bool) : Bool := !night && seenByOthers

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["ר\"ש", "פוטר", "בנשים", "מאי", "טעמא", "דר\"ש"]) ∧
    (tzitzitApplies true v = false ∧ tzitzitApplies false true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 55).take 8 = ["מרבה", "אני", "כסות", "סומא", "שישנה", "בראיה", "אצל", "אחרים"]) ∧
    (tzitzitApplies false true = true ∧ tzitzitApplies n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NightGarmentAndBlindMansGarment
