import VerifiedTalmud.Catalog
/-! 45b:15. The first flag marks holding that life is chiefly in the nose, the second that it is chiefly in the navel. One Sage measures from the nose because life is chiefly there. The flags are as before. The other Sage holds that life is chiefly in the navel, so the measurement is not from the nose. -/
namespace Talmud.MeasuringFromNoseOrNavel
open Catalog

def words : List String := ["מאין", "היו", "מודדין", "במאי", "קמיפלגי", "מר", "סבר", "עיקר", "חיותא", "באפיה", "ומר", "סבר", "עיקר", "חיותא", "בטיבוריה"]

abbrev fromNose (lifeInNose lifeInNavel : Bool) : Bool := lifeInNose && !lifeInNavel

theorem textualCase (n : Bool) :
    ((words.drop 5).take 5 = ["מר", "סבר", "עיקר", "חיותא", "באפיה"]) ∧
    (fromNose true n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a : Bool) :
    ((words.drop 10).take 5 = ["ומר", "סבר", "עיקר", "חיותא", "בטיבוריה"]) ∧
    (fromNose a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MeasuringFromNoseOrNavel
