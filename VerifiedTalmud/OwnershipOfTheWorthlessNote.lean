import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:1. On Rabbi Natan bar Oshaya’s suggested use as a flask cover, compare the debtor’s claim with his denial of the transaction. Under that denial he cannot base ownership of the paper on the loan. Distinguish a claim to repayment from use of the material. With no collectible amount a positive residual value is precisely the paper’s own value. -/
namespace Talmud.OwnershipOfTheWorthlessNote
open Catalog

def words : List String := ["דאמר", "לא", "היו", "דברים", "מעולם"]

def context13ap16 : List String := ["וכי", "מאחר", "שאינו", "גובה", "אמאי", "יחזיר", "אמר", "רבי", "נתן", "בר", "אושעיא", "לצור", "על", "פי", "צלוחיתו", "של", "מלוה"]
def context13ap17 : List String := ["ונהדריה", "להו", "ללוה", "לצור", "על", "פי", "צלוחיתו", "של", "לוה", "לוה", "הוא"]
def claim (admits owesPaper : Bool) := admits && owesPaper
def residual (collectible scrap : Nat) := collectible + scrap
def inPassage (p : Person) : Bool :=
  if p = «rav-natan-b-oshaya» then decide ((context13ap16.drop 6).take 5 = ["אמר", "רבי", "נתן", "בר", "אושעיא"]) else
  false

theorem textualCase (basis : Bool) :
    (inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 0).take 5 = ["דאמר", "לא", "היו", "דברים", "מעולם"]) ∧
    (((context13ap17.drop 3).take 6 = ["לצור", "על", "פי", "צלוחיתו", "של", "לוה"]) ∧ (claim false basis = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases basis <;> decide

theorem consequence (s : Nat) :
    (inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 1).take 4 = ["לא", "היו", "דברים", "מעולם"]) ∧
    (((context13ap17.drop 3).take 6 = ["לצור", "על", "פי", "צלוחיתו", "של", "לוה"]) ∧ (residual 0 s = s ∧ (0 < residual 0 s ↔ 0 < s))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [residual]

end Talmud.OwnershipOfTheWorthlessNote
