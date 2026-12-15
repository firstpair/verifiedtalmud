import VerifiedTalmud.Catalog
/-! 12b:25. Represent the Rabbis’ time allowance by an inclusive bound on the interval from beginning to end. Take two consecutive intervals each lasting the full positive allowance. The outer endpoints control the test. -/
namespace Talmud.TheFullIntervalForEatingAPeras
open Catalog

def words : List String := ["ת\"ש", "וחכמים", "אומרים", "עד", "שישהא", "בכדי", "אכילת", "פרס", "מתחלה", "ועד", "סוף"]

abbrev within58 (start finish limit : Nat) := finish ≤ start + limit

theorem textualCase (s e d l : Nat) :
    ((words.drop 3).take 8 = ["עד", "שישהא", "בכדי", "אכילת", "פרס", "מתחלה", "ועד", "סוף"]) ∧
    (within58 (s+d) (e+d) l ↔ within58 s e l) := by
  refine ⟨by decide, ?_⟩
  unfold within58
  omega

theorem consequence (l : Nat) :
    ((words.drop 8).take 3 = ["מתחלה", "ועד", "סוף"]) ∧
    (0 < l → within58 0 l l ∧ within58 l (l+l) l ∧ ¬ within58 0 (l+l) l) := by
  refine ⟨by decide, ?_⟩
  unfold within58
  omega

end Talmud.TheFullIntervalForEatingAPeras
