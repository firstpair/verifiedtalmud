import VerifiedTalmud.Catalog
/-! 124a:4. For Rava’s prescribed procedure, if the three pieces happen to be equal in measure then total measure determines each one uniquely. For a division into three, completing this particular procedure still requires scraping the coating down to the ground. -/
namespace Talmud.RavaOvenDismantling
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "הכי", "קאמר", "תנור", "שנטמא", "כיצד", "מטהרין", "אותו", "דברי", "הכל", "חולקו", "לשלשה", "וגורר", "את", "הטפילה", "עד", "שיהא", "בארץ"]

abbrev procedure (pieces : Nat) (stripped : Bool) := pieces = 3 ∧ stripped = true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (n a b : Nat) (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אלא", "אמר", "רבא"] ∧
     (words.drop 12).take 2 = ["חולקו", "לשלשה"]) ∧
    (procedure n s → n * a = n * b → a = b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,_⟩ h
  omega

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["וגורר", "את", "הטפילה", "עד", "שיהא", "בארץ"]) ∧
    (procedure 3 s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavaOvenDismantling
