import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87b:10–11. The document says one thousand dinars and she claims one hundred (a maneh). She collects what she claims, without an oath, as the baraita rules. The flags mark that she reduces the sum written and that she says there was a private agreement of trust. A reduced document would be a mere shard unless the agreement explains the larger figure. -/
namespace Talmud.ReducedMarriageContractOnTrust
open Catalog

def paragraph10 : List String := ["ת\"ש", "פוחתת", "תפרע", "שלא", "בשבועה", "כיצד", "היתה", "כתובתה", "אלף", "זוז", "ואמר", "לה", "התקבלת", "כתובתיך", "והיא", "אומרת", "לא", "התקבלתי", "ואינה", "אלא", "מנה", "נפרעת", "שלא", "בשבועה"]
def paragraph11 : List String := ["במאי", "גביא", "בהאי", "שטרא", "האי", "שטרא", "חספא", "בעלמא", "הוא", "אמר", "רבא", "בריה", "דרבה", "באומרת", "אמנה", "היתה", "לי", "ביני", "לבינו:"]

def words : List String := paragraph10 ++ paragraph11
abbrev collect (written claimed : Nat) : Nat := min written claimed
abbrev docValid (reduces trust : Bool) : Bool := !reduces || trust

def inPassage (p : Person) : Bool :=
  if p = «rava-son-of-rabbah» then decide ((words.drop 34).take 3 = ["רבא", "בריה", "דרבה"]) else
  false

theorem textualCase (w c : Nat) :
    (inPassage «rava-son-of-rabbah» = true ∧
     (words.drop 6).take 4 = ["היתה", "כתובתה", "אלף", "זוז"]) ∧
    (w = 1000 → c = 100 → collect w c = 100) := by
  refine ⟨by decide, ?_⟩
  unfold collect
  omega

theorem consequence (r t : Bool) :
    (inPassage «rava-son-of-rabbah» = true ∧
     (words.drop 37).take 5 = ["באומרת", "אמנה", "היתה", "לי", "ביני"]) ∧
    (docValid r t = true ↔ r = false ∨ t = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

end Talmud.ReducedMarriageContractOnTrust
