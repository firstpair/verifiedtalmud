import VerifiedTalmud.Catalog
/-! 51a:19. Rabba says Rabbi Natan; Rava says Rabbi Yehuda HaNasi. The numbers 1 and 2 stand for the two attributions. Rabbi Elazar, who says he does not know, is not modeled because the catalog has several of that name. No: the two attributions differ. Rav Ashi supports Rava from the mishna’s wording. -/
namespace Talmud.WhoTaughtOverreaching
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "אונאה", "זו", "איני", "יודע", "מי", "שנאה", "רבה", "אמר", "לעולם", "רבי", "נתן", "היא", "ותני", "נמי", "בברייתא", "רצה", "רבא", "אמר", "לעולם", "ר'", "יהודה", "הנשיא", "היא", "ומאי", "דשייר", "במתניתין", "קא", "מפרש", "בברייתא", "אמר", "רב", "אשי", "דיקא", "נמי", "דקתני", "אחד", "הלוקח", "ואחד", "המוכר", "ומפרש", "ליה", "ללוקח", "שמע", "מינה", "שיוריה", "שייריה", "למוכר", "שמע", "מינה"]

abbrev attributedTo (followsRabba : Bool) : Nat := if followsRabba then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 9).take 3 = ["רבה", "אמר", "לעולם"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 12).take 3 = ["רבי", "נתן", "היא"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["רבא", "אמר"]) else
  if p = «rabi» then decide ((words.drop 22).take 3 = ["ר'", "יהודה", "הנשיא"]) else
  if p = «rav-ashi» then decide ((words.drop 32).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 4 = ["לעולם", "רבי", "נתן", "היא"]) ∧
    (attributedTo true = 1 ∧ attributedTo false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 5 = ["לעולם", "ר'", "יהודה", "הנשיא", "היא"]) ∧
    (attributedTo true ≠ attributedTo false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoTaughtOverreaching
