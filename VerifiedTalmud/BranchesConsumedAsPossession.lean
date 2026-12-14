import VerifiedTalmud.Catalog
/-! 80a:3. The flags mark that the husband took bundles of vine branches from his wife’s land and that he fed them to his animals. Rav Yehuda treated this as consuming her property. Orlah, seventh-year produce and diverse kinds: three kinds, each counted once. Eating them still counts as use of the land. -/
namespace Talmud.BranchesConsumedAsPossession
open Catalog

def words : List String := ["אמרי", "דייני", "דפומבדיתא", "עבד", "רב", "יהודה", "עובדא", "בחבילי", "זמורות", "רב", "יהודה", "לטעמיה", "דאמר", "רב", "יהודה", "אכלה", "ערלה", "שביעית", "וכלאים", "ה\"ז", "חזקה"]

abbrev treatedAsUse (tookBranches fedAnimals : Bool) : Bool := tookBranches && fedAnimals
abbrev kinds (orlah seventhYear mixtures : Nat) : Nat := orlah + seventhYear + mixtures

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 4 = ["עבד", "רב", "יהודה", "עובדא"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 6 = ["עבד", "רב", "יהודה", "עובדא", "בחבילי", "זמורות"]) ∧
    (treatedAsUse t f = true ↔ t = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 4 = ["אכלה", "ערלה", "שביעית", "וכלאים"]) ∧
    (a = 1 → b = 1 → c = 1 → kinds a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold kinds
  omega

end Talmud.BranchesConsumedAsPossession
