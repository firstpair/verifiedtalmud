import VerifiedTalmud.Catalog
/-! 26a:5–6. Separate prior eligibility from present eligibility in the discussion of the firstborn. The temporary blemish leaves the animal unfit at the outset. The later permanent blemish satisfies the present test. -/
namespace Talmud.TemporaryBlemishBeforeTheFestival
open Catalog

def paragraph5 : List String := ["לשחטיה", "הא", "תם", "הוא", "לא", "צריכא", "דנפל", "ביה", "מומא", "והא", "מוקצה", "הוא"]
def paragraph6 : List String := ["אלא", "דנפל", "ביה", "מום", "עובר", "מערב", "יום", "טוב", "והשתא", "הוה", "ליה", "מום", "קבוע", "מהו", "דתימא", "דדעתיה", "עלויה", "ונשחטיה", "קמ\"ל:"]

def words : List String := paragraph5 ++ paragraph6
abbrev eligible (alreadyFit nowFit : Bool) := alreadyFit && nowFit
abbrev suggested (expected nowFit : Bool) := expected && nowFit

theorem textualCase (n : Bool) :
    ((words.drop 4).take 8 = ["לא", "צריכא", "דנפל", "ביה", "מומא", "והא", "מוקצה", "הוא"]) ∧
    (eligible false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (e : Bool) :
    ((words.drop 15).take 10 = ["מום", "עובר", "מערב", "יום", "טוב", "והשתא", "הוה", "ליה", "מום", "קבוע"] ∧
     (words.drop 25).take 6 = ["מהו", "דתימא", "דדעתיה", "עלויה", "ונשחטיה", "קמ\"ל:"]) ∧
    (suggested e true ≠ eligible false true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TemporaryBlemishBeforeTheFestival
