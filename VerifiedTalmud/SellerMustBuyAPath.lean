import VerifiedTalmud.Catalog
/-! 64a:8. The first flag is Rabbi Akiva’s view, the second that the seller kept the pit. He must buy himself a path through the buyer’s land. ר״ע is Rabbi Akiva. The seller need not buy a path. -/
namespace Talmud.SellerMustBuyAPath
open Catalog

def words : List String := ["וצריך", "ליקח", "לו", "דרך", "דברי", "ר\"ע", "וחכמים", "אומרים", "אינו", "צריך", "וכו':", "מאי", "לאו", "בהא", "קא", "מפלגי"]

abbrev buysPath (akivaView keptPit : Bool) : Bool := akivaView && keptPit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["וצריך", "ליקח", "לו", "דרך"]) ∧
    (buysPath true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 4 = ["וחכמים", "אומרים", "אינו", "צריך"]) ∧
    (buysPath false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SellerMustBuyAPath
