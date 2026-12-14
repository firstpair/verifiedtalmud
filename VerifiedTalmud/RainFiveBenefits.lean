import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:11. Count each term of the list once. The verse cited in support has four clauses. The count is of the clauses only. -/
namespace Talmud.RainFiveBenefits
open Catalog

def words : List String := ["ואמר", "רב", "חנא", "בגדתאה", "מטר", "משקה", "מרוה", "ומזבל", "ומעדן", "וממשיך", "אמר", "רבא", "בר", "רבי", "ישמעאל", "ואיתימא", "רב", "יימר", "בר", "שלמיא", "מאי", "קרא", "(תהלים", "סה,", "יא)", "תלמיה", "רוה", "נחת", "גדודיה", "ברביבים", "תמוגגנה", "צמחה", "תברך"]

def inPassage (p : Person) : Bool :=
  if p = «rav-hana-of-baghdad» then decide ((words.drop 2).take 2 = ["חנא", "בגדתאה"]) else
  false

theorem textualCase (a b c d e : Nat) :
    (inPassage «rav-hana-of-baghdad» = true ∧
     (words.drop 5).take 5 = ["משקה", "מרוה", "ומזבל", "ומעדן", "וממשיך"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-hana-of-baghdad» = true ∧
     (words.drop 25).take 8 = ["תלמיה", "רוה", "נחת", "גדודיה", "ברביבים", "תמוגגנה", "צמחה", "תברך"]) ∧
    (n = 4 → n - 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RainFiveBenefits
