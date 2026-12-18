import VerifiedTalmud.Catalog
/-! 9a:1. Number the gifts: 0 great teruma, 1 first tithe, 2 poor man’s tithe, 3 second tithe, 4 teruma of the tithe. The common people separated only the first. Every gift except the great teruma remains doubtful. -/
namespace Talmud.OnlyTheGreatTeruma
open Catalog

def words : List String := ["לפי", "ששלח", "בכל", "גבולי", "ישראל", "וראה", "שאין", "מפרישין", "אלא", "תרומה", "גדולה", "בלבד"]

abbrev separated2182 (gift : Nat) : Prop := gift = 0
abbrev required2182 (gift : Nat) : Prop := ¬ separated2182 gift

theorem textualCase (g : Nat) :
    ((words.drop 5).take 7 = ["וראה", "שאין", "מפרישין", "אלא", "תרומה", "גדולה", "בלבד"]) ∧
    (required2182 g ↔ g ≠ 0) := by
  refine ⟨by decide, ?_⟩
  unfold required2182 separated2182
  omega

theorem consequence  :
    ((words.drop 6).take 5 = ["שאין", "מפרישין", "אלא", "תרומה", "גדולה"]) ∧
    (((List.range 5).filter (fun g => g ≠ 0)).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyTheGreatTeruma
