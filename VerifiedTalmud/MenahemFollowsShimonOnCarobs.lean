import VerifiedTalmud.Catalog
/-! 73a:1. The first flag marks Rabbi Shimon’s view, the second a carob or sycamore; for the Rabbis these trees are consecrated with the field. It teaches that Rabbi Menaḥem son of Rabbi Yosei holds like Rabbi Shimon: on that view carob and sycamore trees are not consecrated. Rabbi Shimon is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.MenahemFollowsShimonOnCarobs
open Catalog

def words : List String := ["ולימא", "מחלוקת", "רבי", "שמעון", "ורבנן", "הא", "קמ\"ל", "דרבי", "מנחם", "בר'", "יוסי", "כר'", "שמעון", "סבירא", "ליה:"]

abbrev carobConsecrated (followsShimon isCarob : Bool) := !(followsShimon && isCarob)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 3 = ["רבי", "שמעון", "ורבנן"]) else
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 7).take 4 = ["דרבי", "מנחם", "בר'", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 0).take 5 = ["ולימא", "מחלוקת", "רבי", "שמעון", "ורבנן"]) ∧
    (carobConsecrated false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 11).take 4 = ["כר'", "שמעון", "סבירא", "ליה:"]) ∧
    (carobConsecrated true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MenahemFollowsShimonOnCarobs
