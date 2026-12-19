import VerifiedTalmud.Catalog
/-! 71a:4. Speaks, not hears. Deaf and mute. -/
namespace Talmud.DeafAndMute
open Catalog

def words : List String := ["וממאי", "דמדבר", "ואינו", "שומע", "זהו", "חרש", "שומע", "ואינו", "מדבר", "זהו", "אלם", "דכתיב", "(תהלים", "לח,", "יד)", "ואני", "כחרש", "לא", "אשמע", "וכאלם", "לא", "יפתח", "פיו", "ואי", "בעית", "אימא", "כדאמרי", "אינשי", "אישתקיל", "מילוליה"]

abbrev deafSpeaks5007 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["דמדבר", "ואינו", "שומע", "זהו", "חרש"]) ∧
    (deafSpeaks5007 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 8 = ["ואני", "כחרש", "לא", "אשמע", "וכאלם", "לא", "יפתח", "פיו"]) ∧
    (deafSpeaks5007 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeafAndMute
