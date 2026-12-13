import VerifiedTalmud.Catalog
/-! 155b:14. In Abaye’s report Rabbi assigns liability to the second contributor. Rabbi Yose son of Rabbi Yehuda waits for kneading. The difference lies exactly between combining the ingredients and kneading them. For the flour example, once the two ingredients have been combined, both thresholds are reached precisely if kneading has occurred. This conclusion does not extend the example to bran. -/
namespace Talmud.WhoCompletesTheMixture
open Catalog

def words : List String := ["מהלקטין", "לתרנגולין", "כו':", "אמר", "אביי", "אמריתה", "קמיה", "דמר", "מתניתין", "מני", "ואמר", "לי", "ר'", "יוסי", "בר", "יהודה", "היא", "דתניא", "אחד", "נותן", "את", "הקמח", "ואחד", "נותן", "לתוכו", "מים", "האחרון", "חייב", "דברי", "רבי", "ר'", "יוסי", "בר", "יהודה", "אומר", "אינו", "חייב", "עד", "שיגבל"]

def reaches (requireKneading combined kneaded : Bool) := combined && (!requireKneading || kneaded)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 1 = ["אביי"]) else
  if p = «rabi» then decide ((words.drop 28).take 2 = ["דברי", "רבי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 13).take 3 = ["יוסי", "בר", "יהודה"]) else
  false

theorem textualCase (c k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 18).take 10 = ["אחד", "נותן", "את", "הקמח", "ואחד", "נותן", "לתוכו", "מים", "האחרון", "חייב"] ∧
     (words.drop 35).take 4 = ["אינו", "חייב", "עד", "שיגבל"]) ∧
    (reaches false c k ≠ reaches true c k ↔ c = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 26).take 4 = ["האחרון", "חייב", "דברי", "רבי"] ∧
     (words.drop 31).take 8 = ["יוסי", "בר", "יהודה", "אומר", "אינו", "חייב", "עד", "שיגבל"]) ∧
    ((reaches false true k && reaches true true k) = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WhoCompletesTheMixture
