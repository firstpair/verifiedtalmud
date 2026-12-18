import VerifiedTalmud.Catalog
/-! 16a:10. Five measures. Nehemiah 13:25 lists the same five in order. -/
namespace Talmud.ContendAndCurse
open Catalog

def words : List String := ["ומנלן", "דנצינן", "ולייטינן", "ומחינן", "ותלשינן", "שיער", "ומשבעינן", "דכתיב", "(נחמיה", "יג,", "כה)", "ואריב", "עמם", "ואקללם", "ואכה", "מהם", "אנשים", "ואמרטם", "ואשביעם"]

abbrev measures2446 : List String := ["contend","curse","strike","pull hair","adjure"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["ומנלן", "דנצינן", "ולייטינן", "ומחינן", "ותלשינן", "שיער", "ומשבעינן"]) ∧
    (measures2446.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["ואריב", "עמם", "ואקללם", "ואכה", "מהם", "אנשים", "ואמרטם", "ואשביעם"]) ∧
    (measures2446.head? = some "contend" ∧ measures2446.getLast? = some "adjure") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ContendAndCurse
