import VerifiedTalmud.Catalog
/-! 12b:1. The objection includes tree fruit in the exclusion. Use Rav Hanina’s two assignments of dessert. Each side has its own supplementary item. Follow the index alias for Rav Hanina. -/
namespace Talmud.WhiteFigsAsAnAnalogy
open Catalog

def words : List String := ["קיץ", "כבנות", "שוח", "למזבח", "והכתיב", "(ויקרא", "ב,", "יא)", "כי", "כל", "שאור", "וכל", "דבש", "וגו'", "תני", "רב", "חנינא", "כבנות", "שוח", "לאדם"]

inductive Recipient where | person | altar deriving DecidableEq
inductive Item where | figs | supplementary deriving DecidableEq
abbrev serves : Recipient → Item | .person => .figs | .altar => .supplementary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 14).take 3 = ["תני", "רב", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 4 = ["קיץ", "כבנות", "שוח", "למזבח"] ∧
     (words.drop 8).take 5 = ["כי", "כל", "שאור", "וכל", "דבש"]) ∧
    (serves .altar ≠ .figs) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Recipient) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 17).take 3 = ["כבנות", "שוח", "לאדם"]) ∧
    (serves r = .figs ↔ r = .person) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhiteFigsAsAnAnalogy
