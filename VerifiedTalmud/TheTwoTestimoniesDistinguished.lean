import VerifiedTalmud.Catalog
/-! 3b:23. The labels identify the subject of each testimony. The first concerns seclusion. The last concerns defilement. Switching position changes the subject in either direction. -/
namespace Talmud.TheTwoTestimoniesDistinguished
open Catalog

def words : List String := ["תנו", "רבנן", "אי", "זו", "היא", "עדות", "הראשונה", "זו", "עדות", "סתירה", "עדות", "אחרונה", "זו", "עדות", "טומאה"]

inductive Subject where | seclusion | defilement deriving DecidableEq
abbrev testimony (last : Bool) := if last then Subject.defilement else Subject.seclusion

theorem textualCase  :
    ((words.drop 2).take 8 = ["אי", "זו", "היא", "עדות", "הראשונה", "זו", "עדות", "סתירה"]) ∧
    (testimony false = .seclusion) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 10).take 5 = ["עדות", "אחרונה", "זו", "עדות", "טומאה"]) ∧
    (testimony true = .defilement ∧ testimony t ≠ testimony (!t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheTwoTestimoniesDistinguished
