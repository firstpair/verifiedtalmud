import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 114a:1. Keep both Hebrew designations exactly as printed. Use the legal name as the catalog key and the narrative name as its alias. The explicit identification licenses one bearer for the two readings here. The mnemonic preserves which spelling belongs to each genre. -/
namespace Talmud.OneYitzhakUnderTwoPatronymics
open Catalog

def words : List String := ["רבי", "יצחק", "בן", "אחא", "דשמעתא", "הוא", "רבי", "יצחק", "בן", "פנחס", "דאגדתא", "וסימניך", "(שמעו", "נא", "אחיי", "ורעיי)"]

inductive Genre where | law | narrative deriving DecidableEq
def entry : Genre → Person × List String
  | .law => («rabbi-yitzhak-ben-aha», words.take 4)
  | .narrative => («rabbi-yitzhak-ben-aha», (words.drop 6).take 4)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-ben-aha» then decide ((words.drop 0).take 4 = ["רבי", "יצחק", "בן", "אחא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak-ben-aha» = true ∧
     (words.drop 0).take 11 = ["רבי", "יצחק", "בן", "אחא", "דשמעתא", "הוא", "רבי", "יצחק", "בן", "פנחס", "דאגדתא"]) ∧
    ((entry .law).2 = ["רבי","יצחק","בן","אחא"] ∧ (entry .narrative).2 = ["רבי","יצחק","בן","פנחס"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Genre) :
    (inPassage «rabbi-yitzhak-ben-aha» = true ∧
     (words.drop 4).take 7 = ["דשמעתא", "הוא", "רבי", "יצחק", "בן", "פנחס", "דאגדתא"] ∧
     (words.drop 11).take 1 = ["וסימניך"]) ∧
    ((entry a).1 = (entry b).1 ∧ ((entry a).2 = (entry b).2 ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OneYitzhakUnderTwoPatronymics
