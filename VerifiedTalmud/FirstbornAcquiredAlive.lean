import VerifiedTalmud.Catalog
/-! 8b:1–2. The flags record that the animal was brought and that it is unblemished. A true flag marks the firstborn. A false flag marks the sin offering or guilt offering, in which the priests acquire no right while the animal lives. -/
namespace Talmud.FirstbornAcquiredAlive
open Catalog

def paragraph1 : List String := ["אמר", "אביי", "לא", "לעולם", "בתם", "ובבכור", "בחוצה", "לארץ", "ורבי", "שמעון", "היא", "דאמר", "אם", "באו", "תמימין", "יקרבו"]
def paragraph2 : List String := ["מיתיבי", "אמר", "לו", "רבי", "יוחנן", "בן", "נורי", "מה", "לי", "אם", "אינו", "מימר", "בחטאת", "ואשם", "שהרי", "אין", "זכין", "בהן", "בחייהן", "תאמר", "בבכור", "שזכין", "בחייו", "במאי", "עסקינן", "אילימא", "בבעל", "מום", "הא", "דומיא", "דחטאת", "ואשם", "קאמר", "אלא", "לאו", "בתם", "וקתני", "זכין", "בו", "בחייו"]

def words : List String := paragraph1 ++ paragraph2
abbrev offered (came unblemished : Bool) := came && unblemished
abbrev acquiredAlive (firstborn : Bool) := firstborn

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 2 = ["ורבי", "שמעון"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 20).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (c u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 12).take 4 = ["אם", "באו", "תמימין", "יקרבו"]) ∧
    (offered c u = true ↔ c = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 30).take 5 = ["שהרי", "אין", "זכין", "בהן", "בחייהן"] ∧
     (words.drop 35).take 4 = ["תאמר", "בבכור", "שזכין", "בחייו"]) ∧
    (acquiredAlive a ≠ acquiredAlive b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FirstbornAcquiredAlive
