import VerifiedTalmud.Catalog
/-! 85b:5. Ravina asks Rav Ashi. Inside the question the master addresses his servant. The reporting formula is repeated with different addressees. The four-word declaration is followed only by the question marker. The answer is left to the continuation. -/
namespace Talmud.TheOpenQuestionOfNoFurtherBusiness
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "א\"ל", "לעבדו", "אין", "לי", "עסק", "בך", "מהו"]

abbrev formula120 := (words.drop 6).take 4

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["א\"ל", "רבינא", "לרב", "אשי"] ∧
     (words.drop 4).take 2 = ["א\"ל", "לעבדו"]) ∧
    (words[0]? = words[4]? ∧ words[3]? = some "אשי" ∧ words[5]? = some "לעבדו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 5 = ["אין", "לי", "עסק", "בך", "מהו"]) ∧
    (formula120 = ["אין","לי","עסק","בך"] ∧ words.drop 10 = ["מהו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOpenQuestionOfNoFurtherBusiness
