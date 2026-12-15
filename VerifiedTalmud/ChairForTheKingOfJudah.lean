import VerifiedTalmud.Catalog
/-! 28b:11. The vessels are to be removed because of impending ritual impurity. The list follows the reported sequence. The second instruction names Hezekiah king of Judah as the anticipated visitor. This records the narrative’s expectation. -/
namespace Talmud.ChairForTheKingOfJudah
open Catalog

def words : List String := ["בשעת", "פטירתו", "אמר", "להם", "פנו", "כלים", "מפני", "הטומאה", "והכינו", "כסא", "לחזקיהו", "מלך", "יהודה", "שבא:"]

abbrev instructions := ["remove vessels","prepare chair"]
abbrev expectedGuest : Person := «hezekiah»

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 10).take 1 = ["לחזקיהו"]) else
  false

theorem textualCase  :
    (inPassage «hezekiah» = true ∧
     (words.drop 4).take 4 = ["פנו", "כלים", "מפני", "הטומאה"]) ∧
    (instructions.head? = some "remove vessels") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hezekiah» = true ∧
     (words.drop 8).take 6 = ["והכינו", "כסא", "לחזקיהו", "מלך", "יהודה", "שבא:"]) ∧
    (instructions.getLast? = some "prepare chair" ∧ expectedGuest = «hezekiah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChairForTheKingOfJudah
