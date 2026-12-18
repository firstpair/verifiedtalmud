import VerifiedTalmud.Catalog
/-! 24b:14. The flag says whether tissue formed. She observes the days of both a male and a female. -/
namespace Talmud.SacWithFormedTissue
open Catalog

def words : List String := ["מתני׳", "המפלת", "שפיר", "מלא", "מים", "מלא", "דם", "מלא", "גנונים", "אינה", "חוששת", "לולד", "ואם", "היה", "מרוקם", "תשב", "לזכר", "ולנקבה", "המפלת", "סנדל", "או", "שליא", "תשב", "לזכר", "ולנקבה"]

abbrev concern2544 (formed : Bool) : Bool := formed

theorem textualCase  :
    ((words.drop 1).take 11 = ["המפלת", "שפיר", "מלא", "מים", "מלא", "דם", "מלא", "גנונים", "אינה", "חוששת", "לולד"]) ∧
    (concern2544 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["ואם", "היה", "מרוקם", "תשב", "לזכר", "ולנקבה"]) ∧
    (concern2544 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SacWithFormedTissue
