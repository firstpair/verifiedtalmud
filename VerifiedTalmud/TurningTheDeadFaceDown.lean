import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20b:8. The first flag is the drop that falls into the mouth of the dying; the second is turning the dead man face down. Turning the dead face down keeps him from putrefying, whatever the first flag. -/
namespace Talmud.TurningTheDeadFaceDown
open Catalog

def words : List String := ["ממנה", "מסריח", "מסייע", "ליה", "לרבי", "חנינא", "בר", "כהנא", "דא\"ר", "חנינא", "בר", "כהנא", "אמרי", "בי", "רב", "הרוצה", "שלא", "יסריח", "מתו", "יהפכנו", "על", "פניו:"]

abbrev putrefies (dropFell turnedOver : Bool) := dropFell && !turnedOver

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-kahana» then decide ((words.drop 4).take 4 = ["לרבי", "חנינא", "בר", "כהנא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-kahana» = true ∧
     (words.drop 0).take 4 = ["ממנה", "מסריח", "מסייע", "ליה"]) ∧
    (putrefies true false = true ∧ putrefies false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-hanina-b-kahana» = true ∧
     (words.drop 15).take 6 = ["הרוצה", "שלא", "יסריח", "מתו", "יהפכנו", "על"]) ∧
    (putrefies d true = false ∧ putrefies d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TurningTheDeadFaceDown
