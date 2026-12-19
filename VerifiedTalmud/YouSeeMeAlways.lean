import VerifiedTalmud.Catalog
/-! 6b:4–5. Why. Day and night. -/
namespace Talmud.YouSeeMeAlways
open Catalog

def paragraph4 : List String := ["מאי", "איריא", "ברשות", "הרבים", "אפילו", "רשות", "היחיד", "נמי", "רשות", "הרבים", "איצטריכא", "ליה", "מהו", "דתימא", "נימא", "ליה", "סוף", "סוף", "הא", "בעית", "לאצטנועי", "מבני", "רשות", "הרבים"]
def paragraph5 : List String := ["קמ\"ל", "דא\"ל", "רבים", "ביממא", "חזו", "לי", "בליליא", "לא", "חזו", "לי", "את", "בין", "ביממא", "בין", "בליליא", "חזית", "לי", "אי", "נמי", "רבים", "כי", "קאימנא", "חזו", "לי", "כי", "יתיבנא", "לא", "חזו", "לי", "את", "חזית", "לי", "בין", "כי", "קאימנא", "בין", "כי", "יתיבנא", "רבים", "כי", "מעיינו", "חזו", "לי", "כי", "לא", "מעיינו", "לא", "חזו", "לי", "את", "ממילא", "נמי", "חזית", "לי"]

def words : List String := paragraph4 ++ paragraph5
abbrev protest4807 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["מאי", "איריא", "ברשות", "הרבים"]) ∧
    (protest4807 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 7 = ["את", "בין", "ביממא", "בין", "בליליא", "חזית", "לי"]) ∧
    (protest4807 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YouSeeMeAlways
