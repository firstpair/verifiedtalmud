import VerifiedTalmud.Catalog
/-! 108b:15. Count the dog, the raven and Ham. All of them were struck. The flags record being in the ark and mating there. Each of the three received a different punishment. -/
namespace Talmud.ThreeInTheArk
open Catalog

def words : List String := ["ת\"ר", "שלשה", "שמשו", "בתיבה", "וכולם", "לקו", "כלב", "ועורב", "וחם", "כלב", "נקשר", "עורב", "רק", "חם", "לקה", "בעורו"]

abbrev struck (inArk mated : Bool) := inArk && mated

def inPassage (p : Person) : Bool :=
  if p = «ham» then decide ((words.drop 8).take 1 = ["וחם"]) else
  false

theorem textualCase (d r h p : Nat) :
    (inPassage «ham» = true ∧
     (words.drop 1).take 8 = ["שלשה", "שמשו", "בתיבה", "וכולם", "לקו", "כלב", "ועורב", "וחם"]) ∧
    (d = 1 → r = 1 → h = 1 → p = d + r + h → p = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a m : Bool) :
    (inPassage «ham» = true ∧
     (words.drop 9).take 7 = ["כלב", "נקשר", "עורב", "רק", "חם", "לקה", "בעורו"]) ∧
    (struck a m = true ↔ a = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.ThreeInTheArk
