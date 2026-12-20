import VerifiedTalmud.Catalog
/-! 30a:6. Separate proof of each transfer. Repeating the intermediary’s assertion supplies an account of the first sale, which still needs evidentiary support. Rava accepts the objection on the next page. Assume no independent defense or proof of the first sale. The acknowledged predecessor then has the objection however strong the later link. -/
namespace Talmud.BuyersAdmissionOfPriorTitle
open Catalog

def words : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "מאי", "בעית", "בהאי", "ארעא", "אמר", "ליה", "מפלניא", "זבינתה", "דאמר", "לי", "דזבנה", "מינך", "אמר", "ליה", "את", "לאו", "קא", "מודית"]
def context30bp1 : List String := ["דהאי", "ארעא", "דידי", "היא", "ואת", "לא", "זבינתה", "מינאי", "זיל", "לאו", "בעל", "דברים", "דידי", "את", "אמר", "רבא", "דינא", "קאמר", "ליה:"]


def links (firstSale secondSale : Bool) := firstSale && secondSale
def exposedBuyer (admits firstSale secondSale : Bool) := admits && !links firstSale secondSale

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context30bp1.drop 14).take 2 = ["אמר", "רבא"]) else
  false

theorem chain (proved : Bool) :
    ((words.drop 10).take 6 = ["מפלניא", "זבינתה", "דאמר", "לי", "דזבנה", "מינך"]) ∧
    (links proved true = proved) := by
  refine ⟨by decide, ?_⟩
  cases proved <;> decide

theorem priorClaim (admits later : Bool) :
    (inPassage «rava» = true ∧
     (context30bp1.drop 4).take 4 = ["ואת", "לא", "זבינתה", "מינאי"] ∧
     (words.drop 18).take 4 = ["את", "לאו", "קא", "מודית"]) ∧
    (exposedBuyer admits false later = admits) := by
  refine ⟨by decide, ?_⟩
  cases admits <;> cases later <;> decide

end Talmud.BuyersAdmissionOfPriorTitle
