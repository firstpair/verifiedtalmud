import VerifiedTalmud.Catalog
/-! 119a:4. The flags mark a firstborn and property already possessed by the father. A firstborn takes no double share in property that was only due to the father, and the land had not yet been possessed. He answers with tent pegs: Hepher had possessions in the wilderness, so the firstborn’s share applies to what was possessed. -/
namespace Talmud.ZelophehadsDoubleShareInTentPegs
open Catalog

def words : List String := ["ושהיה", "בכור", "נוטל", "שני", "חלקים:", "ואמאי", "ראוי", "הוא", "ואין", "הבכור", "נוטל", "בראוי", "כבמוחזק", "אמר", "רב", "יהודה", "אמר", "שמואל", "ביתדות", "אהלים"]

abbrev doubleShare (firstborn possessed : Bool) : Bool := firstborn && possessed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 2 = ["שמואל", "ביתדות"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 5 = ["ואין", "הבכור", "נוטל", "בראוי", "כבמוחזק"]) ∧
    (doubleShare f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 2 = ["ביתדות", "אהלים"]) ∧
    (doubleShare true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ZelophehadsDoubleShareInTentPegs
