import VerifiedTalmud.Catalog
/-! 26b:17. If the priest giving the blessing had to agree both with the nazirite and with the priest serving in the Temple, the opposing grape-seed rulings would conflict. Choosing the service comparison determines permission and blocks applying the nazirite comparison to this feature. -/
namespace Talmud.GrapeSeedAnalogy
open Catalog

def words : List String := ["מתקיף", "לה", "אבוה", "דרבי", "זירא", "ואמרי", "לה", "אושעיא", "בר", "זבדא", "אי", "מה", "נזיר", "אסור", "בחרצן", "אף", "כהן", "מברך", "אסור", "בחרצן", "א\"ר", "יצחק", "אמר", "קרא", "לשרתו", "ולברך", "בשמו", "מה", "משרת", "מותר", "בחרצן", "אף", "כהן", "מברך", "מותר", "בחרצן"]

def accords (source outcome : Bool) := outcome = source

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 21).take 2 = ["יצחק", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 10).take 10 = ["אי", "מה", "נזיר", "אסור", "בחרצן", "אף", "כהן", "מברך", "אסור", "בחרצן"] ∧
     (words.drop 27).take 9 = ["מה", "משרת", "מותר", "בחרצן", "אף", "כהן", "מברך", "מותר", "בחרצן"]) ∧
    (¬∃ b, accords false b ∧ accords true b) := by
  refine ⟨by decide, ?_⟩
  simp [accords]

theorem consequence (b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 24).take 3 = ["לשרתו", "ולברך", "בשמו"] ∧
     (words.drop 31).take 5 = ["אף", "כהן", "מברך", "מותר", "בחרצן"]) ∧
    (accords true b → b = true ∧ ¬accords false b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> simp [accords]

end Talmud.GrapeSeedAnalogy
