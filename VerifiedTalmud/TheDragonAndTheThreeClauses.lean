import VerifiedTalmud.Catalog
/-! 43a:1–3. Limit the comparison to the two proposed readings. The argument excludes the dragon from the cited formation ban and appeals to the rule for found vessels. The question tests consistency of subject across the three clauses. It leaves the resolution for the next passage. -/
namespace Talmud.TheDragonAndTheThreeClauses
open Catalog

def paragraph1 : List String := ["הני", "אין", "צורת", "דרקון", "לא"]
def paragraph2 : List String := ["אלא", "פשיטא", "במוצא", "וכדתנן", "המוצא", "כלים", "ועליהם", "צורת", "חמה"]
def paragraph3 : List String := ["רישא", "וסיפא", "במוצא", "ומציעתא", "בעושה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive Mode1312 where
  | finding | making
  deriving DecidableEq
open Mode1312
abbrev dragon1312 (m : Mode1312) := m = finding
abbrev uniform1312 (a b c : Mode1312) := a = b ∧ b = c

theorem textualCase  :
    ((words.drop 0).take 5 = ["הני", "אין", "צורת", "דרקון", "לא"] ∧
     (words.drop 5).take 3 = ["אלא", "פשיטא", "במוצא"]) ∧
    (dragon1312 finding ∧ ¬ dragon1312 making) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Mode1312) :
    ((words.drop 14).take 5 = ["רישא", "וסיפא", "במוצא", "ומציעתא", "בעושה"]) ∧
    (uniform1312 finding m finding ↔ m ≠ making) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheDragonAndTheThreeClauses
