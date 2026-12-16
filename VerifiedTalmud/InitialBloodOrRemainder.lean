import VerifiedTalmud.Catalog
/-! 81b:4–5. Assume the initial applications already share a site. For a mixture involving the remainder, a shared site for that remainder would be necessary. The reply limits the case to initial applications. The teaching can concern non-nullification regardless of where remainders belong. -/
namespace Talmud.InitialBloodOrRemainder
open Catalog

def paragraph4 : List String := ["מאי", "לאו", "סוף", "עולה", "ובכור", "ושמע", "מינה", "מקום", "עולה", "מקום", "שירים"]
def paragraph5 : List String := ["לא", "תחילת", "עולה", "ובכור", "ומאי", "קמ\"ל", "דאין", "עולין", "מבטלין", "זה", "את", "זה", "מולקח", "מדם", "הפר", "ומדם", "השעיר", "נפקא", "תנאי", "היא", "איכא", "דנפקא", "ליה", "מהכא", "ואיכא", "דנפקא", "ליה", "מהכא"]

def words : List String := paragraph4 ++ paragraph5
abbrev tests159 (finalPortion commonSite : Bool) := !finalPortion || commonSite

theorem textualCase (c : Bool) :
    ((words.drop 0).take 5 = ["מאי", "לאו", "סוף", "עולה", "ובכור"] ∧
     (words.drop 5).take 6 = ["ושמע", "מינה", "מקום", "עולה", "מקום", "שירים"]) ∧
    (tests159 true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 11).take 4 = ["לא", "תחילת", "עולה", "ובכור"] ∧
     (words.drop 17).take 6 = ["דאין", "עולין", "מבטלין", "זה", "את", "זה"]) ∧
    (tests159 false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.InitialBloodOrRemainder
