import VerifiedTalmud.Catalog
/-! 74b:1–2. The flag says whether a sage annulled. Not betrothed. -/
namespace Talmud.SageVersusPhysician
open Catalog

def paragraph1 : List String := ["ממאנת", "והולכת", "לה"]
def paragraph2 : List String := ["תנו", "רבנן", "הלכה", "אצל", "חכם", "והתירה", "מקודשת", "אצל", "רופא", "וריפא", "אותה", "אינה", "מקודשת", "מה", "בין", "חכם", "לרופא", "חכם", "עוקר", "את", "הנדר", "מעיקרו", "ורופא", "אינו", "מרפא", "אלא", "מכאן", "ולהבא"]

def words : List String := paragraph1 ++ paragraph2
abbrev betrothed4056 (sage : Bool) : Bool := sage

theorem textualCase  :
    ((words.drop 5).take 5 = ["הלכה", "אצל", "חכם", "והתירה", "מקודשת"]) ∧
    (betrothed4056 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["אצל", "רופא", "וריפא", "אותה", "אינה", "מקודשת"]) ∧
    (betrothed4056 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SageVersusPhysician
