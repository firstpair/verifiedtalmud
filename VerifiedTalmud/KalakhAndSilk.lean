import VerifiedTalmud.Catalog
/-! 20b:9–10. They sat before Rabbana Neḥemya, brother of the Exilarch, who is not in the catalog. A separate listing shows two fabrics; the Gemara then distinguishes plain silk from the kind Abaye named. -/
namespace Talmud.KalakhAndSilk
open Catalog

def paragraph9 : List String := ["רבין", "ואביי", "הוו", "יתבי", "קמיה", "דרבנא", "נחמיה", "אחוה", "דריש", "גלותא", "חזייה", "דהוה", "לביש", "מטכסא", "א\"ל", "רבין", "לאביי", "היינו", "כלך", "דתנן", "א\"ל", "אנן", "שירא", "פרנדא", "קרינן", "ליה"]
def paragraph10 : List String := ["מיתיבי", "השיראים", "והכלך", "והסיריקין", "חייבין", "בציצית", "(תיובתא", "דרבין)", "תיובתא", "איבעית", "אימא", "שירא", "לחוד", "ושירא", "פרנדא", "לחוד:"]

def words : List String := paragraph9 ++ paragraph10
abbrev saidTo (p : Person) : Option Person := if p = «ravin» then some «abaye» else none
abbrev sameFabric (sameName listedSeparately : Bool) := sameName && !listedSeparately

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 0).take 2 = ["רבין", "ואביי"]) else
  if p = «abaye» then decide ((words.drop 16).take 1 = ["לאביי"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 3 = ["היינו", "כלך", "דתנן"]) ∧
    (saidTo «ravin» = some «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 5 = ["השיראים", "והכלך", "והסיריקין", "חייבין", "בציצית"]) ∧
    (sameFabric n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.KalakhAndSilk
