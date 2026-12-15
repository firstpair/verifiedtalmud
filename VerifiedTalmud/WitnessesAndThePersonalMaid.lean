import VerifiedTalmud.Catalog
/-! 73a:19–20. The Mishnah excludes being alone and extends acceptable presence beyond ordinary witnesses to a slave. The exception rests on familiarity. The ordinary maidservant qualifies and her own maidservant is excluded. -/
namespace Talmud.WitnessesAndThePersonalMaid
open Catalog

def paragraph19 : List String := ["מתני׳", "לא", "תתייחד", "עמו", "אלא", "בפני", "עדים"]
def paragraph20 : List String := ["אפי'", "על", "פי", "עבד", "אפי'", "ע\"פ", "שפחה", "חוץ", "משפחתה", "מפני", "שלבה", "גס", "בה", "בשפחתה"]

def words : List String := paragraph19 ++ paragraph20
inductive Presence where | alone | witnesses | slave | maid | ownMaid deriving DecidableEq
abbrev allowed (p : Presence) := p ∈ [Presence.witnesses,.slave,.maid]

theorem textualCase  :
    ((words.drop 1).take 6 = ["לא", "תתייחד", "עמו", "אלא", "בפני", "עדים"] ∧
     (words.drop 7).take 4 = ["אפי'", "על", "פי", "עבד"]) ∧
    (¬ allowed .alone ∧ allowed .witnesses ∧ allowed .slave) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["חוץ", "משפחתה", "מפני", "שלבה", "גס", "בה"]) ∧
    (allowed .maid ∧ ¬ allowed .ownMaid) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesAndThePersonalMaid
