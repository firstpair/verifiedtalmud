import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26a:2–3. First flag: the item moves by his direct force; second: the wind carries it. Flying chaff carried by the wind is not his arrow (Rabbi Yose taken as rabbi-yose-b-chalafta). First flag: the wind assists the act; second: the objection is accepted. Mareimar said it is like winnowing with the wind’s help, so the beaters are liable. -/
namespace Talmud.FlyingChaffAndRabbiYosesArrows
open Catalog

def paragraph2 : List String := ["דבי", "בר", "מריון", "בריה", "דרבין", "כי", "הוה", "נפצי", "כיתנא", "הוה", "אזלא", "רקתא", "ומזקא", "אינשי", "אתו", "לקמיה", "דרבינא", "אמר", "להו", "כי", "אמרינן", "מודה", "ר'", "יוסי", "בגירי", "דיליה", "הני", "מילי", "דקא", "אזלא", "מכחו", "הכא", "זיקא", "הוא", "דקא", "ממטי", "לה"]
def paragraph3 : List String := ["מתקיף", "לה", "מר", "בר", "רב", "אשי", "מאי", "שנא", "מזורה", "ורוח", "מסייעתו", "אמרוה", "קמיה", "דמרימר", "אמר", "להו", "היינו", "זורה", "ורוח", "מסייעתו"]

def words : List String := paragraph2 ++ paragraph3
abbrev ownArrow (directForce : Bool) (windCarries : Bool) : Bool := directForce && !windCarries
abbrev likeWinnowing (windAssists objectionAccepted : Bool) : Bool := windAssists && objectionAccepted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 23).take 1 = ["יוסי"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 39).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «mareimar» then decide ((words.drop 50).take 1 = ["דמרימר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «mareimar» = true ∧
     (words.drop 26).take 5 = ["הני", "מילי", "דקא", "אזלא", "מכחו"]) ∧
    (ownArrow true false = true ∧ ownArrow d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «mareimar» = true ∧
     (words.drop 53).take 4 = ["היינו", "זורה", "ורוח", "מסייעתו"]) ∧
    (likeWinnowing true true = true ∧ likeWinnowing w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FlyingChaffAndRabbiYosesArrows
