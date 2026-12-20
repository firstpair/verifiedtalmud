import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67b:1, 67b:3. Compare the two bare occurrences of Gad and the form prefixed by lamed in the citation. Treat this as the explanation of an expression, without identifying the biblical patriarch. The original classifications and the last three words of Yehuda’s two glosses coincide. Here the bare form Dan appears twice, including the end of the quotation from Amos. -/
namespace Talmud.GadAndDanInTwoFormulas
open Catalog

def paragraph1 : List String := ["האומר", "גד", "גדי", "וסנוק", "לא", "אשכי", "ובושכי", "יש", "בו", "משום", "דרכי", "האמורי", "ר'", "יהודה", "אומר", "גד", "אינו", "אלא", "לשון", "ע\"ז", "שנאמר", "(ישעיהו", "סה,", "יא)", "העורכים", "לגד", "שלחן"]
def paragraph3 : List String := ["דונו", "דני", "יש", "בו", "משום", "דרכי", "האמורי", "ר'", "יהודה", "אומר", "אין", "דן", "אלא", "לשון", "ע\"ז", "שנאמר", "(עמוס", "ח,", "יד)", "הנשבעים", "באשמת", "שומרון", "ואמרו", "חי", "אלהיך", "דן"]
def words : List String := paragraph1 ++ paragraph3

def common := (paragraph1.drop 7).take 5
def gloss := (paragraph1.drop 17).take 3

def inPassage (p : Person) : Bool :=
  if p = «gad-fortune» then decide ((words.drop 1).take 2 = ["גד", "גדי"]) else
  if p = «dan-formula» then decide ((words.drop 37).take 2 = ["אין", "דן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 3 = ["יהודה", "אומר", "גד"]) else
  false

theorem twoClassifications :
    (inPassage «gad-fortune» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["האומר", "גד", "גדי"] ∧
     (words.drop 7).take 5 = ["יש", "בו", "משום", "דרכי", "האמורי"] ∧
     (words.drop 13).take 7 = ["יהודה", "אומר", "גד", "אינו", "אלא", "לשון", "ע\"ז"] ∧
     (words.drop 24).take 3 = ["העורכים", "לגד", "שלחן"]) ∧
    (paragraph1[1]? = paragraph1[15]? ∧ paragraph1[25]? = some "לגד" ∧ paragraph1.count "גד" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem parallelClassification :
    (inPassage «dan-formula» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 7 = ["דונו", "דני", "יש", "בו", "משום", "דרכי", "האמורי"] ∧
     (words.drop 35).take 7 = ["יהודה", "אומר", "אין", "דן", "אלא", "לשון", "ע\"ז"] ∧
     (words.drop 50).take 3 = ["חי", "אלהיך", "דן"]) ∧
    ((paragraph3.drop 2).take 5 = common ∧ (paragraph3.drop 12).take 3 = gloss ∧ paragraph3[11]? = paragraph3.getLast? ∧ paragraph3.count "דן" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GadAndDanInTwoFormulas
