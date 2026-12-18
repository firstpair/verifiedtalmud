import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 47a:5. Even Judah’s eight days of water libation leave two cited differences on day eight.
MODEL: Test a proposed minimum count of distinctions against the two inventories, not an actual halakhic threshold.
-/
namespace Talmud.EighthDifferences
open Catalog

def support (v : Option Person) (threshold : Nat) :=
  threshold ≤ if v=some «rabbi-yehudah-b-ilai» then 2 else 3

def attribution5 : List String := ["וא\"ר", "לוי", "בר", "חמא", "ואיתימא", "ר'", "חמא", "בר", "חנינא", "תדע", "שהרי", "חלוק", "בג'", "דברים", "בסוכה", "ולולב", "וניסוך", "המים", "ולרבי", "יהודה", "דאמר", "בלוג", "היה", "מנסך", "כל", "שמונה", "הרי", "חלוק", "בב'", "דברים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-levi-b-hama» then decide ((attribution5.drop 1).take 3 = ["לוי", "בר", "חמא"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((attribution5.drop 5).take 4 = ["ר'", "חמא", "בר", "חנינא"]) else
  false

theorem fragile (t : Nat) :
    (participant «rabbi-levi-b-hama» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    (support none t ∧ ¬support (some «rabbi-yehudah-b-ilai») t ↔ t=3) := by
  refine ⟨by decide, ?_⟩
  simp [support]; omega

theorem robust (t : Nat) :
    (participant «rabbi-levi-b-hama» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    (support none t ∧ support (some «rabbi-yehudah-b-ilai») t ∧ 1<t ↔ t=2) := by
  refine ⟨by decide, ?_⟩
  simp [support]; omega

end Talmud.EighthDifferences
