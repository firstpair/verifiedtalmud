import VerifiedTalmud.Catalog
/-! 115a:28. Track only the wine owner’s barrel. Assume it can hold the rescued honey and that the liquids are kept separate. Pour removes wine alone. Saving transfers honey only to an empty vessel. The fragment gives no compensation rule. -/
namespace Talmud.TheBarrelFreedForHoney
open Catalog

def words : List String := ["מתני׳", "זה", "בא", "בחביתו", "של", "יין", "וזה", "בא", "בכדו", "של", "דבש", "נסדקה", "חבית", "של", "דבש", "ושפך", "זה", "את", "יינו", "והציל", "את", "הדבש", "לתוכו"]

inductive Contents where | wine | empty | honey deriving DecidableEq
abbrev pour : Contents → Contents | .wine => .empty | c => c
abbrev save : Contents → Contents | .empty => .honey | c => c

theorem textualCase  :
    ((words.drop 3).take 3 = ["בחביתו", "של", "יין"] ∧
     (words.drop 15).take 8 = ["ושפך", "זה", "את", "יינו", "והציל", "את", "הדבש", "לתוכו"]) ∧
    ((pour .wine, save (pour .wine)) = (.empty, .honey)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Contents) :
    ((words.drop 15).take 8 = ["ושפך", "זה", "את", "יינו", "והציל", "את", "הדבש", "לתוכו"]) ∧
    (save (pour c) ≠ pour (save c) ↔ c = .wine) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheBarrelFreedForHoney
