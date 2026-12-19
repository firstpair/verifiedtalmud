import VerifiedTalmud.Catalog
/-! 88a:1–2. The flag says whether it covers all. Full spread is pure. -/
namespace Talmud.FullBloomInGarments
open Catalog

def paragraph1 : List String := ["לפריחה", "בבגדים", "שהיא", "טהורה"]
def paragraph2 : List String := ["נאמרה", "קרחת", "וגבחת", "באדם", "ונאמרה", "קרחת", "וגבחת", "בבגדים", "מה", "להלן", "פרח", "בכולו", "טהור", "אף", "כאן", "פרח", "בכולו", "טהור"]

def words : List String := paragraph1 ++ paragraph2
abbrev pure3762 (fullBloom : Bool) : Bool := fullBloom

theorem textualCase  :
    ((words.drop 0).take 4 = ["לפריחה", "בבגדים", "שהיא", "טהורה"]) ∧
    (pure3762 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 10 = ["מה", "להלן", "פרח", "בכולו", "טהור", "אף", "כאן", "פרח", "בכולו", "טהור"]) ∧
    (pure3762 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FullBloomInGarments
