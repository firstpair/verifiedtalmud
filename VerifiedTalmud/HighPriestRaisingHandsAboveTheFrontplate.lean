import VerifiedTalmud.Catalog
/-! 38a:1. Codes: 0 to the shoulders or not above the frontplate, 1 above the head. In the country to the shoulders; in the Temple above their heads, except the High Priest on the first view. Rabbi Yehuda, the Tanna Rabbi Yehuda bar Ilai, says even the High Priest raises them, citing Aaron lifting his hands; anyone the model marks as citing it is he. -/
namespace Talmud.HighPriestRaisingHandsAboveTheFrontplate
open Catalog

def words : List String := ["ככתבו", "ובמדינה", "בכינויו", "במדינה", "כהנים", "נושאים", "את", "ידיהן", "כנגד", "כתפיהן", "ובמקדש", "על", "גבי", "ראשיהן", "חוץ", "מכהן", "גדול", "שאינו", "מגביה", "את", "ידיו", "למעלה", "מן", "הציץ", "ר'", "יהודה", "אומר", "אף", "כהן", "גדול", "מגביה", "ידיו", "למעלה", "מן", "הציץ", "שנאמר", "(ויקרא", "ט,", "כב)", "וישא", "אהרן", "את", "ידיו", "אל", "העם", "ויברכם"]

abbrev handHeight (temple highPriest yehudaView : Bool) : Nat := if !temple then 0 else if highPriest && !yehudaView then 0 else 1
abbrev cites (p : Person) : Bool := decide (p = «rabbi-yehudah-b-ilai»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 2 = ["ר'", "יהודה"]) else
  if p = «aaron» then decide ((words.drop 40).take 1 = ["אהרן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 10).take 7 = ["ובמקדש", "על", "גבי", "ראשיהן", "חוץ", "מכהן", "גדול"]) ∧
    (handHeight false false false = 0 ∧ handHeight true false false = 1 ∧ handHeight true true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 39).take 6 = ["וישא", "אהרן", "את", "ידיו", "אל", "העם"]) ∧
    (handHeight true true true = 1 ∧ ∀ p : Person, cites p = true → p = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.HighPriestRaisingHandsAboveTheFrontplate
