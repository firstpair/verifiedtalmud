import VerifiedTalmud.Catalog
/-! 9b:24. The previous paragraph names Rav Ashi and the aligned English explicitly continues his argument here. Assume a single insertion. Hashkivenu is grouped with redemption. In the second case the opening verse belongs to the prayer. Both cases keep the intervening words inside an adjacent liturgical unit. -/
namespace Talmud.AshiAndTheExtendedBlessing
open Catalog

def words : List String := ["דאי", "לא", "תימא", "הכי", "ערבית", "היכי", "מצי", "סמיך", "והא", "בעי", "למימר", "השכיבנו", "אלא", "כיון", "דתקינו", "רבנן", "השכיבנו", "כגאולה", "אריכתא", "דמיא", "ה\"נ", "כיון", "דקבעוה", "רבנן", "בתפלה", "כתפלה", "אריכתא", "דמיא."]

abbrev joined1229 (partOfRedemption partOfPrayer : Bool) := partOfRedemption || partOfPrayer

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["דאי", "לא", "תימא", "הכי"]) else
  false

theorem textualCase (r p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 7 = ["כיון", "דתקינו", "רבנן", "השכיבנו", "כגאולה", "אריכתא", "דמיא"]) ∧
    (joined1229 r p = false ↔ r = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 3 = ["כגאולה", "אריכתא", "דמיא"] ∧
     (words.drop 25).take 3 = ["כתפלה", "אריכתא", "דמיא."]) ∧
    (joined1229 true false = joined1229 false true ∧ joined1229 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshiAndTheExtendedBlessing
