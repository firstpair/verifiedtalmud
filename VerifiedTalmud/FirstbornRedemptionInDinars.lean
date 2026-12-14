import VerifiedTalmud.Catalog
/-! 50a:7. Amounts are in thirds of a dinar. By Rava’s Torah sela of three and a third dinars, five sela are 50 thirds; seventeen dinars are 51 thirds, one third more, which Rav Ashi asked back. The Hebrew reads תלתא; the reading “one third” follows the English and Rava’s value of the sela. After the Sages’ addition, five sela are twenty dinars, 60 thirds, so three more dinars are owed. -/
namespace Talmud.FirstbornRedemptionInDinars
open Catalog

def words : List String := ["רב", "אשי", "שדר", "ליה", "שבסר", "זוזי", "לרב", "אחא", "בריה", "דרבינא", "בפדיון", "הבן", "שלח", "ליה", "לישדר", "לי", "מר", "תלתא", "יתירתא", "דאיכא", "עלוייהו", "שלח", "ליה", "לשדר", "לי", "מר", "תלתא", "אחרינא", "דאוסיפו", "עילוייהו"]

abbrev redemptionThirds (rabbinicAddition : Bool) : Nat := if rabbinicAddition then 60 else 50

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "שדר"]) else
  if p = «rav-aha-b-ravina» then decide ((words.drop 6).take 4 = ["לרב", "אחא", "בריה", "דרבינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-ravina» = true ∧
     (words.drop 2).take 4 = ["שדר", "ליה", "שבסר", "זוזי"]) ∧
    (51 - redemptionThirds false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-ravina» = true ∧
     (words.drop 26).take 4 = ["תלתא", "אחרינא", "דאוסיפו", "עילוייהו"]) ∧
    (redemptionThirds true - 51 = 9 ∧ redemptionThirds true = 3 * 20) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornRedemptionInDinars
