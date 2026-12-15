import VerifiedTalmud.Catalog
/-! 113a:14–15. He makes the meat heavier, robs people and causes blood to be absorbed in the limbs: three. The flags mark that he sells the meat and that the only problem is the harm to buyers. On that reading it would be permitted for himself when he does not sell; the dilemma stands (teiku). -/
namespace Talmud.BreakingTheNeckBeforeDeath
open Catalog

def paragraph14 : List String := ["אמר", "שמואל", "משום", "ר'", "חייא", "השובר", "מפרקתה", "של", "בהמה", "קודם", "שתצא", "נפשה", "הרי", "זה", "מכביד", "את", "הבשר", "וגוזל", "את", "הבריות", "ומבליע", "דם", "באברים"]
def paragraph15 : List String := ["איבעיא", "להו", "היכי", "קאמר", "מכביד", "את", "הבשר", "וגוזל", "את", "הבריות", "משום", "דמבליע", "דם", "באברים", "הא", "לדידיה", "שפיר", "דמי", "או", "דלמא", "לדידיה", "נמי", "אסור", "תיקו:"]

def words : List String := paragraph14 ++ paragraph15
abbrev neckHarms (heavier robs absorbs : Nat) : Nat := heavier + robs + absorbs
abbrev permittedForHimself (sellsIt onlyHarmToBuyers : Bool) : Bool := !sellsIt && onlyHarmToBuyers

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 4).take 1 = ["חייא"]) else
  false

theorem textualCase (h r a : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 12).take 11 = ["הרי", "זה", "מכביד", "את", "הבשר", "וגוזל", "את", "הבריות", "ומבליע", "דם", "באברים"]) ∧
    (h = 1 → r = 1 → a = 1 → neckHarms h r a = 3) := by
  refine ⟨by decide, ?_⟩
  unfold neckHarms
  omega

theorem consequence (s o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 37).take 9 = ["הא", "לדידיה", "שפיר", "דמי", "או", "דלמא", "לדידיה", "נמי", "אסור"]) ∧
    (permittedForHimself s o = true ↔ s = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.BreakingTheNeckBeforeDeath
