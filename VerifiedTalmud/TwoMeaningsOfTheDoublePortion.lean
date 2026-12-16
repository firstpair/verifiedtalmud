import VerifiedTalmud.Catalog
/-! 122b:15. Take a common ordinary share as one unit. Under the first reading the firstborn receives twice that unit regardless of the combined ordinary shares. Compare the shares without rounding by multiplying through by three. Equality requires the ordinary heirs together to take exactly one unit. -/
namespace Talmud.TwoMeaningsOfTheDoublePortion
open Catalog

def words : List String := ["ת\"ר", "(דברים", "כא,", "יז)", "לתת", "לו", "פי", "שנים", "פי", "שנים", "כאחד", "אתה", "אומר", "פי", "שנים", "כאחד", "או", "אינו", "אלא", "פי", "שנים", "בכל", "הנכסים", "ודין", "הוא"]

abbrev estate535 (ordinaryTotal unit : Nat) := ordinaryTotal + 2 * unit

theorem textualCase (t u : Nat) :
    ((words.drop 4).take 7 = ["לתת", "לו", "פי", "שנים", "פי", "שנים", "כאחד"]) ∧
    (estate535 t u - t = 2*u) := by
  refine ⟨by decide, ?_⟩
  unfold estate535
  omega

theorem consequence (t u : Nat) :
    ((words.drop 16).take 7 = ["או", "אינו", "אלא", "פי", "שנים", "בכל", "הנכסים"]) ∧
    (3*(2*u) = 2*estate535 t u ↔ t = u) := by
  refine ⟨by decide, ?_⟩
  unfold estate535
  omega

end Talmud.TwoMeaningsOfTheDoublePortion
