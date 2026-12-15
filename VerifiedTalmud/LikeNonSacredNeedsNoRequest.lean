import VerifiedTalmud.Catalog
/-! 14a:1–3. The first flag marks a vow like non-sacred food, the second that the mishna teaches it. Had it not been taught, one would think the vow needs a request for dissolution. Ravina, who says this, is not named because the catalog does not settle which Ravina. The first flag marks Rabbi Yehuda’s view, the second that the first clause already ruled on laḥullin. For him the ruling repeats the first clause. -/
namespace Talmud.LikeNonSacredNeedsNoRequest
open Catalog

def paragraph1 : List String := ["לאו", "אתה", "שומע", "הן", "ואלא", "רבי", "יהודה", "היינו", "רישא"]
def paragraph2 : List String := ["איידי", "דקתני", "כבשר", "חזיר", "כעבודת", "כוכבים", "להכי", "קתני", "חולין"]
def paragraph3 : List String := ["רבינא", "אמר", "הכי", "קתני", "אלו", "מותרין", "כחולין", "כבשר", "חזיר", "כעבודת", "כוכבים", "ואי", "לא", "תנא", "חולין", "הוה", "אמינא", "בעי", "שאלה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev needsRequest (likeNonSacred taught : Bool) : Bool := likeNonSacred && !taught
abbrev redundant (yehudaView firstClause : Bool) : Bool := yehudaView && firstClause

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 8 = ["ואי", "לא", "תנא", "חולין", "הוה", "אמינא", "בעי", "שאלה"]) ∧
    (needsRequest true false = true ∧ needsRequest true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["ואלא", "רבי", "יהודה", "היינו", "רישא"]) ∧
    (redundant true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LikeNonSacredNeedsNoRequest
