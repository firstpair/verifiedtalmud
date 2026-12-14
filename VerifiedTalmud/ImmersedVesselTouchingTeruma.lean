import VerifiedTalmud.Catalog
/-! 75a:7–8. Rabbi Zeira: it teaches about touching, beside the verses about eating, so two verses each have their own task. After immersion the vessel is pure for second tithe, but for teruma it remains impure until sunset. The flags mark teruma and sunset. -/
namespace Talmud.ImmersedVesselTouchingTeruma
open Catalog

def paragraph7 : List String := ["(ויקרא", "יא,", "לב)", "במים", "יובא", "וטמא", "עד", "הערב", "למה", "לי", "א\"ר", "זירא", "לנגיעה"]
def paragraph8 : List String := ["דתניא", "וטמא", "יכול", "לכל", "ת\"ל", "וטהר", "אי", "וטהר", "יכול", "לכל", "ת\"ל", "וטמא", "הא", "כיצד", "כאן", "למעשר", "כאן", "לתרומה"]

def words : List String := paragraph7 ++ paragraph8
abbrev versesNeeded (eating touching : Nat) : Nat := eating + touching
abbrev permittedTouch (teruma sunset : Bool) := !teruma || sunset

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 10).take 3 = ["א\"ר", "זירא", "לנגיעה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 5 = ["במים", "יובא", "וטמא", "עד", "הערב"]) ∧
    (versesNeeded 1 1 = 2 ∧ versesNeeded a b = b + a) := by
  refine ⟨by decide, ?_⟩
  unfold versesNeeded
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 27).take 4 = ["כאן", "למעשר", "כאן", "לתרומה"]) ∧
    (permittedTouch false s = true ∧ permittedTouch true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ImmersedVesselTouchingTeruma
