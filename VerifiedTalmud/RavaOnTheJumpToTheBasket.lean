import VerifiedTalmud.Catalog
/-! 20a:3. Liability for eating from a basket slung behind someone could be explained by liability even for ordinary reaching. The model tests possible explanations. A jump supplies a separate explanation. With that explanation available the stated liability cannot distinguish the two positions on ordinary reaching. -/
namespace Talmud.RavaOnTheJumpToTheBasket
open Catalog

def words : List String := ["לימא", "מסייע", "ליה", "היתה", "קופתו", "מופשלת", "לאחוריו", "ופשטה", "צוארה", "ואכלה", "ממנו", "חייבת", "כדאמר", "רבא", "בקופצת", "הכא", "נמי", "בקופצת"]

abbrev explains (ordinaryLiability jumped : Bool) := ordinaryLiability || jumped

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["קופתו", "מופשלת", "לאחוריו"] ∧
     (words.drop 9).take 3 = ["ואכלה", "ממנו", "חייבת"]) ∧
    (explains true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["כדאמר", "רבא", "בקופצת", "הכא", "נמי", "בקופצת"]) ∧
    (explains o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavaOnTheJumpToTheBasket
