import VerifiedTalmud.Catalog
/-! 37a:6. The first flag says the owner designated the birds when buying them, the second that the priest designated them by his act of offering. Rav Ḥisda rules that the pairs are not designated except in one of these two ways, so the mishna’s stipulation simply follows his rule. It teaches that the law follows Rav Ḥisda: until the owner or the priest designates them, the birds remain unassigned, so a stipulation made at the time of purchase takes effect. -/
namespace Talmud.BirdPairsFixedOnlyAtPurchaseOrRite
open Catalog

def words : List String := ["אי", "הכי", "מאי", "למימרא", "קמ\"ל", "כדרב", "חסדא", "דאמר", "רב", "חסדא", "אין", "הקינין", "מתפרשות"]

abbrev pairDesignated (atPurchaseByOwner atRiteByPriest : Bool) : Bool := atPurchaseByOwner || atRiteByPriest

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 3 = ["דאמר", "רב", "חסדא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 10).take 3 = ["אין", "הקינין", "מתפרשות"]) ∧
    (pairDesignated false false = false ∧ pairDesignated o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 4).take 3 = ["קמ\"ל", "כדרב", "חסדא"]) ∧
    (pairDesignated true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BirdPairsFixedOnlyAtPurchaseOrRite
