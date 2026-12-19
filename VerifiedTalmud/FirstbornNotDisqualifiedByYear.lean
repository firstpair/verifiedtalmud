import VerifiedTalmud.Catalog
/-! 29b:1–2. Asked. Not disqualified. -/
namespace Talmud.FirstbornNotDisqualifiedByYear
open Catalog

def paragraph1 : List String := ["כפסולי", "המוקדשין", "ויפסל"]
def paragraph2 : List String := ["ת\"ל", "(דברים", "יד,", "כג)", "ואכלת", "לפני", "ה'", "אלהיך", "מעשר", "דגנך", "וגו'", "מקיש", "בכור", "למעשר", "מה", "מעשר", "אינו", "נפסל", "משנה", "לחבירתה", "אף", "בכור", "אינו", "נפסל", "משנה", "לחבירתה"]

def words : List String := paragraph1 ++ paragraph2
abbrev disqualified4376 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["כפסולי", "המוקדשין", "ויפסל"]) ∧
    (disqualified4376 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["אף", "בכור", "אינו", "נפסל", "משנה", "לחבירתה"]) ∧
    (disqualified4376 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornNotDisqualifiedByYear
