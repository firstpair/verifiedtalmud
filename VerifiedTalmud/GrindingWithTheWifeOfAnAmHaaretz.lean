import VerifiedTalmud.Catalog
/-! 6b:3–4. The flags mark the ḥaver’s wife being impure and the view of Rabbi Shimon ben Elazar. The first tanna allows grinding while she is impure; Rabbi Shimon ben Elazar forbids it even then, because the other woman gives her grain to eat. The flags mark an act she can rationalize and an act of exchanging produce. She tells herself “the ox eats from its threshing”, so she gives grain away; she has no such excuse for exchanging. -/
namespace Talmud.GrindingWithTheWifeOfAnAmHaaretz
open Catalog

def paragraph3 : List String := ["רבי", "שמעון", "בן", "אלעזר", "אומר", "אף", "בזמן", "שהיא", "טמאה", "לא", "תטחון", "מפני", "שחבירתה", "נותנת", "לה", "ואוכלת"]
def paragraph4 : List String := ["השתא", "מיגזל", "גזלה", "חלופי", "מיבעיא", "אמר", "רב", "יוסף", "התם", "נמי", "מוריא", "ואמרה", "תורא", "מדישיה", "קאכיל"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayGrind (impure followsShimonBenElazar : Bool) : Bool := impure && !followsShimonBenElazar
abbrev suspectedOf (rationalized replacing : Bool) : Bool := rationalized && !replacing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 0).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 6 = ["אף", "בזמן", "שהיא", "טמאה", "לא", "תטחון"]) ∧
    (mayGrind i true = false ∧ mayGrind true false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 3 = ["תורא", "מדישיה", "קאכיל"]) ∧
    (suspectedOf true false = true ∧ suspectedOf r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GrindingWithTheWifeOfAnAmHaaretz
