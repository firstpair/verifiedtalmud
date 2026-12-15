import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 34a:8. He voided the bill twice, and the third time Rav Yehuda extracted it against his will and had it written: two voided extractions and one final, three in all. The flags mark that the husband instructed the witnesses, that they wrote, and that he was seen running after them (his disclosure that he did not want it). The bill’s validity depends only on the first two, so the running flag changes nothing; Rav Yehuda is assumed to be Rav Yehuda bar Yeḥezkel, Abaye’s precedent. -/
namespace Talmud.SonInLawOfYirmeyaBiraa
open Catalog

def words : List String := ["ואמר", "אביי", "מנא", "אמינא", "לה", "דרב", "יהודה", "אשקליה", "גיטא", "לחתניה", "דר'", "ירמיה", "ביראה", "ובטליה", "תנא", "אשקליה", "ובטליה", "הדר", "תנא", "ואשקליה", "על", "כרחיה", "ואמר", "להו", "לסהדי", "אותיבו", "קרי", "באוניכו", "וכתובו", "ליה", "ואי", "סלקא", "דעתך", "גלוי", "דעתא", "בגיטא", "מילתא", "היא", "הא", "חזו", "ליה", "דקא", "רהיט", "בתרייהו"]

abbrev extractions (voided final : Nat) : Nat := voided + final
abbrev billValid (instructed written ranAfterThem : Bool) : Bool := instructed && written

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  if p = «yirmeya-biraa» then decide ((words.drop 11).take 2 = ["ירמיה", "ביראה"]) else
  false

theorem textualCase (v f : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «yirmeya-biraa» = true ∧
     (words.drop 15).take 7 = ["אשקליה", "ובטליה", "הדר", "תנא", "ואשקליה", "על", "כרחיה"]) ∧
    (v = 2 → f = 1 → extractions v f = 3) := by
  refine ⟨by decide, ?_⟩
  unfold extractions
  omega

theorem consequence (i w r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «yirmeya-biraa» = true ∧
     (words.drop 30).take 8 = ["ואי", "סלקא", "דעתך", "גלוי", "דעתא", "בגיטא", "מילתא", "היא"]) ∧
    (billValid i w r = billValid i w false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> cases r <;> decide

end Talmud.SonInLawOfYirmeyaBiraa
