import VerifiedTalmud.Catalog
/-! 61a:4. The first flag marks slaughter at its proper time, the second slaughter for someone other than its owner. A Paschal lamb slaughtered during the rest of the year with a change of owner. The flags are as before. It is like a Paschal lamb with no owner at its proper time, and is disqualified. -/
namespace Talmud.PaschalLambSlaughteredBeforeItsTime
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "פסח", "ששחטו", "בשאר", "ימות", "השנה", "בשינוי", "בעלים", "נעשה", "כמי", "שאין", "לו", "בעלים", "בזמנו", "ופסול:"]

abbrev valid (inSeason changedOwner : Bool) : Bool := inSeason || !changedOwner

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 7 = ["פסח", "ששחטו", "בשאר", "ימות", "השנה", "בשינוי", "בעלים"]) ∧
    (valid false true = false ∧ valid s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["נעשה", "כמי", "שאין", "לו", "בעלים", "בזמנו", "ופסול:"]) ∧
    (valid true c = true ∧ valid false c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PaschalLambSlaughteredBeforeItsTime
