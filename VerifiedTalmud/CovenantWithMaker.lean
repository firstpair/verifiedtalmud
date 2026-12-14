import VerifiedTalmud.Catalog
/-! 22b:3. The flag marks the one who made her a vessel, in the words of the saying. The transmitter, Rav Shmuel bar Unya, has no catalog entry. They differ exactly when one of them fits the description and the other does not. -/
namespace Talmud.CovenantWithMaker
open Catalog

def words : List String := ["אמר", "רב", "שמואל", "בר", "אוניא", "משמיה", "דרב", "אשה", "גולם", "היא", "ואינה", "כורתת", "ברית", "אלא", "למי", "שעשאה", "כלי", "שנאמר", "(ישעיהו", "נד,", "ה)", "כי", "בועליך", "עושיך", "ה'", "צבאות", "שמו"]

abbrev covenant (madeVessel : Bool) := madeVessel

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 7 = ["ואינה", "כורתת", "ברית", "אלא", "למי", "שעשאה", "כלי"]) ∧
    (covenant m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 3 = ["אשה", "גולם", "היא"]) ∧
    (covenant a ≠ covenant b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CovenantWithMaker
