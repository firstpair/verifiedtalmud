import VerifiedTalmud.Catalog
/-! 98b:6–7. The first flag says the ruling follows Rabbi Yishmael, the second that the Sages decreed for converts. Under Rabbi Akiva the prohibition weakens after the wife’s death and nothing was decreed, so he is permitted. Rabbi Yishmael holds the mother-in-law stays forbidden after the wife’s death, and the Sages decreed it for a convert too; both together forbid her. -/
namespace Talmud.ConvertAndHisMotherInLaw
open Catalog

def paragraph6 : List String := ["מתה", "אשתו", "מותר", "בחמותו", "ואיכא", "דתני", "אסור", "בחמותו", "חדא", "כר'", "ישמעאל", "וחדא", "כר'", "עקיבא"]
def paragraph7 : List String := ["מאן", "דאסר", "כר'", "ישמעאל", "דאמר", "חמותו", "לאחר", "מיתה", "באיסורא", "קיימא", "וגבי", "גר", "גזרו", "ביה", "רבנן", "ומאן", "דשרי", "כרבי", "עקיבא", "דאמר", "חמותו", "לאחר", "מיתה", "קלש", "ליה", "איסורא", "וגבי", "גר", "לא", "גזרו", "ביה", "רבנן:"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbiddenMotherInLaw (yishmaelView decreedForConvert : Bool) : Bool := yishmaelView && decreedForConvert

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 2 = ["כר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 11).take 3 = ["וחדא", "כר'", "עקיבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["מתה", "אשתו", "מותר", "בחמותו"]) ∧
    (forbiddenMotherInLaw false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 5 = ["חמותו", "לאחר", "מיתה", "באיסורא", "קיימא"]) ∧
    (forbiddenMotherInLaw true true = true ∧ forbiddenMotherInLaw y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ConvertAndHisMotherInLaw
