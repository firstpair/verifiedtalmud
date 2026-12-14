import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20b:7–8. The first flag says the roofing is a mat, the second that it has an upturned edge. Rabbi Ḥananya, nephew of Rabbi Yehoshua, reports an elder’s ruling that one may roof with a mat; Rabbi Yehoshua agreed, and Rav Ḥisda limits it to a mat without an upturned edge. Ulla says the Meḥoza mats would be fit for roofing were it not for their upturned edge; with an edge, fitness depends on whether the item is such a mat. -/
namespace Talmud.MatRoofingAndTheUpturnedEdge
open Catalog

def paragraph7 : List String := ["תניא", "א\"ר", "חנניה", "כשירדתי", "לגולה", "מצאתי", "זקן", "אחד", "ואמר", "לי", "מסככין", "בבודיא", "וכשבאתי", "אצל", "ר'", "יהושע", "אחי", "אבא", "הודה", "לדבריו", "אמר", "רב", "חסדא", "והוא", "דלית", "ליה", "גדנפא"]
def paragraph8 : List String := ["אמר", "עולא", "הני", "בודיתא", "דבני", "מחוזא", "אלמלא", "קיר", "שלהן", "מסככין", "בהו", "תניא", "נמי", "הכי", "מסככין", "בבודיא", "ואם", "יש", "להן", "קיר", "אין", "מסככין", "בהן:"]

def words : List String := paragraph7 ++ paragraph8
abbrev roofOk (isMat hasEdge : Bool) : Bool := !(isMat && hasEdge)

def inPassage (p : Person) : Bool :=
  if p = «hananyah-nephew-of-rabbi-yehoshua» then decide ((words.drop 2).take 2 = ["חנניה", "כשירדתי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 14).take 4 = ["ר'", "יהושע", "אחי", "אבא"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 2 = ["רב", "חסדא"]) else
  if p = «ulla» then decide ((words.drop 27).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase  :
    (inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 10).take 2 = ["מסככין", "בבודיא"] ∧
     (words.drop 23).take 4 = ["והוא", "דלית", "ליה", "גדנפא"]) ∧
    (roofOk true false = true ∧ roofOk true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 33).take 5 = ["אלמלא", "קיר", "שלהן", "מסככין", "בהו"]) ∧
    (roofOk m true = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MatRoofingAndTheUpturnedEdge
