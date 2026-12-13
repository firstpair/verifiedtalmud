import VerifiedTalmud.Catalog
/-! 32a:17. Parse the final three subject and occasion pairs in the institution attributed to Moses. -/
namespace Talmud.MosesFestivalReadings
open Catalog

def words : List String := ["הלכות", "פסח", "בפסח", "הלכות", "עצרת", "בעצרת", "הלכות", "חג", "בחג:"]

def subjects (p : Person) := if p = «moses» then [words[1]?,words[4]?,words[7]?] else []
def occasions := [words[2]?,words[5]?,words[8]?]
def timed : Option String → Option String
  | some s => some ("ב" ++ s)
  | none => none
def stripColon (o : Option String) := if o = some "בחג:" then some "בחג" else o
theorem matchAll : (subjects «moses»).map timed = occasions.map stripColon ∧
    (subjects «moses»).Nodup ∧ none ∉ subjects «moses» := by decide
theorem unique (a b : Option String) (ha : a ∈ subjects «moses») (hb : b ∈ subjects «moses»)
    (h : timed a = timed b) : a = b := by
  have u : ∀ x ∈ subjects «moses», ∀ y ∈ subjects «moses», timed x = timed y → x = y := by decide
  exact u _ ha _ hb h

end Talmud.MosesFestivalReadings
