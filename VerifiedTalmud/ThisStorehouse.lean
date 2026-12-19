import VerifiedTalmud.Catalog
/-! 95b:1–3. This one. This. -/
namespace Talmud.ThisStorehouse
open Catalog

def paragraph1 : List String := ["וזהו", "אוצר", "ששנו", "חכמים", "במשנתינו"]
def paragraph2 : List String := ["אלא", "מתני'", "נמי", "דאמר", "ליה", "זה"]
def paragraph3 : List String := ["קשיא", "זה", "אזה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev this5546 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["וזהו", "אוצר", "ששנו", "חכמים", "במשנתינו"]) ∧
    (this5546 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["אלא", "מתני'", "נמי", "דאמר", "ליה", "זה"]) ∧
    (this5546 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisStorehouse
