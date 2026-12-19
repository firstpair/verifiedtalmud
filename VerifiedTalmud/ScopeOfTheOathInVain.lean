import VerifiedTalmud.Catalog
/-! 29b:7. Take the categories as independent exhaustive pairs in the Mishnah. Their product covers every combination, including a disqualified relative outside court. Limit the classification to an oath in vain as defined here. The stated sanction requires deliberate personal utterance. A negative value denotes absence of this ground alone. -/
namespace Talmud.ScopeOfTheOathInVain
open Catalog

def words : List String := ["שבועת", "שוא", "נוהגת", "באנשים", "ובנשים", "ברחוקים", "ובקרובים", "בכשרין", "ובפסולין", "בפני", "ב\"ד", "ושלא", "בפני", "ב\"ד", "ומפי", "עצמו", "וחייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "פטור"]

structure Setting where
  woman : Bool
  relative : Bool
  qualified : Bool
  inCourt : Bool
def covered (s : Setting) :=
  (s.woman || !s.woman) && (s.relative || !s.relative) &&
  (s.qualified || !s.qualified) && (s.inCourt || !s.inCourt)
def lashes (s : Setting) (own deliberate : Bool) := covered s && own && deliberate

theorem textualCase (s : Setting) :
    ((words.drop 0).take 14 = ["שבועת", "שוא", "נוהגת", "באנשים", "ובנשים", "ברחוקים", "ובקרובים", "בכשרין", "ובפסולין", "בפני", "ב\"ד", "ושלא", "בפני", "ב\"ד"]) ∧
    (covered s = true) := by
  refine ⟨by decide, ?_⟩
  rcases s with ⟨w,r,q,c⟩
  cases w <;> cases r <;> cases q <;> cases c <;> decide

theorem consequence (s : Setting) (own intent : Bool) :
    ((words.drop 14).take 9 = ["ומפי", "עצמו", "וחייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "פטור"]) ∧
    (lashes s own intent = true ↔ own = true ∧ intent = true) := by
  refine ⟨by decide, ?_⟩
  have all : covered s = true := by
    rcases s with ⟨w,r,q,c⟩
    cases w <;> cases r <;> cases q <;> cases c <;> decide
  simp [lashes, all]

end Talmud.ScopeOfTheOathInVain
