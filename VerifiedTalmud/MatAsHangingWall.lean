import VerifiedTalmud.Catalog
/-! 16b:11. Take the wall as ten handbreadths and the mat as seven; the remainder, just under three in the text, is closed by proximity. The first flag marks a partition hanging from above; the second, that one follows Rabbi Yosei. -/
namespace Talmud.MatAsHangingWall
open Catalog

def words : List String := ["מיתיבי", "מחצלת", "שבעה", "ומשהו", "מתרת", "בסוכה", "משום", "דופן", "כי", "תניא", "ההיא", "בסוכה", "גדולה", "ומאי", "קא", "משמע", "לן", "דמשלשלין", "דפנות", "מלמעלה", "למטה", "כרבי", "יוסי"]

abbrev wallValid (hungFromAbove followsYose : Bool) := !hungFromAbove || followsYose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 3 = ["למטה", "כרבי", "יוסי"]) else
  false

theorem textualCase (h m : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 7 = ["מחצלת", "שבעה", "ומשהו", "מתרת", "בסוכה", "משום", "דופן"]) ∧
    (h = 10 → m = 7 → h - m = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 6 = ["דמשלשלין", "דפנות", "מלמעלה", "למטה", "כרבי", "יוסי"]) ∧
    (wallValid true y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.MatAsHangingWall
