import VerifiedTalmud.Catalog
/-! 8b:19. Rav Adda bar Mattana (the text spells מתנה; the catalog entry rav-adda-b-matna has מתנא) objects to Rava. The objection opens a baraita about one’s cross beam; the flags mark a baraita source and a contradiction with Rava. The baraita’s content continues in the next paragraph. -/
namespace Talmud.AddaBarMattanaObjectsToRava
open Catalog

def words : List String := ["איתיביה", "רב", "אדא", "בר", "מתנה", "לרבא", "היתה", "קורתו"]

abbrev objectionRaised (fromBaraita contradicts : Bool) : Bool := fromBaraita && contradicts
abbrev objector : Person := «rav-adda-b-matna»
abbrev addressee : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 1).take 4 = ["רב", "אדא", "בר", "מתנה"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["איתיביה", "רב", "אדא", "בר", "מתנה", "לרבא"]) ∧
    (objector = «rav-adda-b-matna» ∧ addressee = «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 2 = ["היתה", "קורתו"]) ∧
    (objectionRaised true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AddaBarMattanaObjectsToRava
