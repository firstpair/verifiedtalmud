import VerifiedTalmud.Catalog
/-! 115a:9. The flags mark that the owner despaired and that the authority accepts Rav Ḥisda’s ruling. For Abaye, Rav and Rabbi Yoḥanan disagree, so the side that rejects Rav Ḥisda never allows a claim against the buyer. They dispute Rav Ḥisda’s ruling that before despair the owner may claim from thief or buyer; after despair even that ruling gives no claim against the buyer. -/
namespace Talmud.AbayeOnTheDisputeOverRavHisda
open Catalog

def words : List String := ["ולאביי", "דאמר", "פליגי", "במאי", "פליגי", "בדרב", "חסדא"]

abbrev mayClaimFromBuyer (ownerDespaired acceptsRavHisda : Bool) : Bool := !ownerDespaired && acceptsRavHisda

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["ולאביי", "דאמר"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["בדרב", "חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["ולאביי", "דאמר", "פליגי"]) ∧
    (mayClaimFromBuyer d false = false ∧ mayClaimFromBuyer false true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 3).take 4 = ["במאי", "פליגי", "בדרב", "חסדא"]) ∧
    (mayClaimFromBuyer true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AbayeOnTheDisputeOverRavHisda
