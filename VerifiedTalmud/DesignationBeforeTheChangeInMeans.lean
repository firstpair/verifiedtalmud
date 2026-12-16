import VerifiedTalmud.Catalog
/-! 28a:21. Times start with the separation of the money. A declaration in this interval precedes the increase in means. Placing the declaration at separation itself works exactly when separation preceded the change of means. -/
namespace Talmud.DesignationBeforeTheChangeInMeans
open Catalog

def words : List String := ["אלא", "מאי", "אית", "לך", "למימר", "שכבר", "אמר", "משעת", "ענייתו", "ה\"נ", "שכבר", "אמר", "משעת", "הפרשתו"]

abbrev during424 (setAside spoken wealth : Nat) := setAside ≤ spoken ∧ spoken < wealth

theorem textualCase (s t w : Nat) :
    ((words.drop 5).take 4 = ["שכבר", "אמר", "משעת", "ענייתו"]) ∧
    (during424 s t w → t ≠ w) := by
  refine ⟨by decide, ?_⟩
  unfold during424
  omega

theorem consequence (s w : Nat) :
    ((words.drop 9).take 5 = ["ה\"נ", "שכבר", "אמר", "משעת", "הפרשתו"]) ∧
    (during424 s s w ↔ s < w) := by
  refine ⟨by decide, ?_⟩
  unfold during424
  omega

end Talmud.DesignationBeforeTheChangeInMeans
