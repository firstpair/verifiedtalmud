import VerifiedTalmud.Catalog
/-! 109b:7–8. In the exchange about Rabbi Zeira’s versions of Rav, compare treating the absence of a parallel remedy as unnecessary or as insufficient. Both readings treat the heart alike and diverge only for the other item. Hold the cooking case to its own milk as in the following baraita. Explicit permission selects the lenient reading regardless of subsequent remedial action. This contrasts a positive statement with an inference from silence. -/
namespace Talmud.TheScopeOfTheRemedy
open Catalog

def paragraph7 : List String := ["ת\"ש", "הכחל", "קורעו", "ומוציא", "את", "חלבו", "לא", "קרעו", "אינו", "עובר", "עליו", "הלב", "קורעו", "ומוציא", "את", "דמו", "לא", "קרעו", "קורעו", "לאחר", "בשולו", "ומותר", "לב", "הוא", "דבעי", "קריעה", "אבל", "כחל", "לא", "בעי", "קריעה"]
def paragraph8 : List String := ["דלמא", "לב", "הוא", "דסגי", "ליה", "בקריעה", "אבל", "כחל", "לא", "סגי", "ליה", "בקריעה"]
def context109bp5 : List String := ["ואיכא", "דאמרי", "א\"ר", "זירא", "אמר", "רב", "אינו", "עובר", "עליו", "ואסור", "לימא", "מסייע", "ליה", "אינו", "עובר", "עליו", "מיעבר", "הוא", "דלא", "עבר", "הא", "איסורא", "איכא"]
def context109bp9 : List String := ["תניא", "כלישנא", "קמא", "דרב", "כחל", "שבשלו", "בחלבו", "מותר", "קבה", "שבשלה", "בחלבה", "אסור"]
def words : List String := paragraph7 ++ paragraph8

def permitted (heart remedied lenient : Bool) := if heart then remedied else lenient

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context109bp5.drop 3).take 1 = ["זירא"]) else
  if p = «rav» then decide ((context109bp5.drop 4).take 2 = ["אמר", "רב"]) else
  false

theorem reading (heart later : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 9 = ["לב", "הוא", "דבעי", "קריעה", "אבל", "כחל", "לא", "בעי", "קריעה"]) ∧
    (permitted heart later true ≠ permitted heart later false ↔ heart = false) := by
  refine ⟨by decide, ?_⟩
  cases heart <;> cases later <;> decide

theorem independentSource (later view : Bool) :
    (inPassage «rav» = true ∧
     (context109bp9.drop 0).take 4 = ["תניא", "כלישנא", "קמא", "דרב"] ∧
     (context109bp9.drop 4).take 4 = ["כחל", "שבשלו", "בחלבו", "מותר"] ∧
     (words.drop 31).take 12 = ["דלמא", "לב", "הוא", "דסגי", "ליה", "בקריעה", "אבל", "כחל", "לא", "סגי", "ליה", "בקריעה"]) ∧
    ((permitted false later view = true ↔ view = true) ∧ permitted true true view = true) := by
  refine ⟨by decide, ?_⟩
  cases later <;> cases view <;> decide

end Talmud.TheScopeOfTheRemedy
