import VerifiedTalmud.Catalog
/-! 72b:3–4. An area for sowing a ḥomer of barley is redeemed for fifty silver shekels. The first flag marks following the time of redemption, the second that trees and land are both consecrated then. Rabbi Shimon (taken to be Rabbi Shimon bar Yoḥai) follows the time of redemption, so trees consecrated with their land would be redeemed with it, not separately. -/
namespace Talmud.TreesAndLandRedeemedSeparately
open Catalog

def paragraph3 : List String := ["במאי", "אוקימתא", "לה", "כרבי", "שמעון", "אימא", "סיפא", "ולא", "עוד", "אלא", "אפילו", "הקדיש", "את", "האילנות", "וחזר", "והקדיש", "את", "הקרקע", "כשהוא", "פודה", "פודה", "את", "האילנות", "בשוייהן", "וחוזר", "ופודה", "בית", "זרע", "חומר", "שעורים", "בחמשים", "שקל", "כסף"]
def paragraph4 : List String := ["ואי", "ר'", "שמעון", "ליזיל", "בתר", "פדיון", "וניפרקו", "אגב", "ארעייהו", "דהא", "שמעינן", "ליה", "לר\"ש", "דאזיל", "בתר", "פדיון"]

def words : List String := paragraph3 ++ paragraph4
abbrev redemption (homers : Nat) : Nat := 50 * homers
abbrev treesSeparate (followsRedemptionTime bothConsecrated : Bool) : Bool := !(followsRedemptionTime && bothConsecrated)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 3 = ["ואי", "ר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 7 = ["בית", "זרע", "חומר", "שעורים", "בחמשים", "שקל", "כסף"]) ∧
    (redemption 1 = 50 ∧ redemption 2 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 36).take 3 = ["ליזיל", "בתר", "פדיון"]) ∧
    (treesSeparate true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TreesAndLandRedeemedSeparately
