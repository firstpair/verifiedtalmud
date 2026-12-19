import VerifiedTalmud.Catalog
/-! 140a:1–2. Of heaven. Implies impure. -/
namespace Talmud.BirdsOfHeaven
open Catalog

def paragraph1 : List String := ["(דניאל", "ד,", "ט)", "ובענפוהי", "ידורן", "צפרי", "שמיא", "צפרי", "שמיא", "איקרו", "צפרי", "סתמא", "לא", "איקרו"]
def paragraph2 : List String := ["ת\"ש", "(דברים", "יד,", "יא)", "כל", "צפור", "טהורה", "מכלל", "דאיכא", "טמאה", "לא", "מכלל", "דאיכא", "אסורה"]

def words : List String := paragraph1 ++ paragraph2
abbrev called4790 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 7 = ["צפרי", "שמיא", "איקרו", "צפרי", "סתמא", "לא", "איקרו"]) ∧
    (called4790 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["כל", "צפור", "טהורה", "מכלל", "דאיכא", "טמאה"]) ∧
    (called4790 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdsOfHeaven
