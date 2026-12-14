import VerifiedTalmud.Catalog
/-! 23b:10–12. The verse names two garments, the tunic and the trousers (the second input). Rabbi Yoḥanan holds the same applies to the mitre and the belt, so all four are worn. He limits the priest to the two named garments; the words “his linen garment” teach that it must fit him. So he wears fewer garments than on Rabbi Yoḥanan’s view. -/
namespace Talmud.GarmentsForRemovingTheAshes
open Catalog

def paragraph10 : List String := ["ור'", "יוחנן", "גלי", "רחמנא", "בכתונת", "ומכנסים", "והוא", "הדין", "למצנפת", "ואבנט"]
def paragraph11 : List String := ["ומאי", "שנא", "הני", "מדו", "בד", "מדו", "כמדתו", "מכנסי", "בד", "לכדתניא", "מנין", "שלא", "יהא", "דבר", "קודם", "למכנסים", "שנאמר", "(ויקרא", "ו,", "ג)", "ומכנסי", "בד", "ילבש", "על", "בשרו"]
def paragraph12 : List String := ["וריש", "לקיש", "מדו", "כמדתו", "מדאפקיה", "רחמנא", "בלשון", "מדו", "שלא", "יהא", "דבר", "קודם", "למכנסים", "מעל", "בשרו", "נפקא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev garmentsWorn (yochanan : Bool) (named : Nat) : Nat := if yochanan then 4 else named

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["ור'", "יוחנן", "גלי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 35).take 3 = ["וריש", "לקיש", "מדו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 8 = ["גלי", "רחמנא", "בכתונת", "ומכנסים", "והוא", "הדין", "למצנפת", "ואבנט"]) ∧
    (garmentsWorn true 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 2 = ["מדו", "כמדתו"]) ∧
    (garmentsWorn false 2 = 2 ∧ garmentsWorn false 2 < garmentsWorn true 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GarmentsForRemovingTheAshes
