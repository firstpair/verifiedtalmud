import VerifiedTalmud.Catalog
/-! 31b:9–10. The flags mark unwittingness about the oath’s liability and unwittingness about the facts. Whatever the first flag, forgetting the testimony itself exempts. Rav Kahana, who disputed with Rav Asi, is left unnamed by the project’s convention; Rav Asi is the Babylonian Amora. The flags mark that “and it is hidden” is written and that the unwittingness is total. One might have thought that where the word is written even total unwittingness makes one liable; Rav teaches otherwise. -/
namespace Talmud.UnwittingOfTheTestimony
open Catalog

def paragraph9 : List String := ["ואין", "חייבין", "על", "שגגתה", "גרידתא", "לימא", "תנינא", "לדרב", "כהנא", "ודרב", "אסי"]
def paragraph10 : List String := ["לא", "אע\"ג", "דתנן", "איצטריך", "ס\"ד", "אמינא", "הכא", "הוא", "דלא", "כתיב", "ונעלם", "דבעינן", "שוגג", "דומיא", "דמזיד", "אבל", "התם", "דכתיב", "ונעלם", "אפילו", "שגגתה", "כל", "דהו", "קמ\"ל:"]

def words : List String := paragraph9 ++ paragraph10
abbrev liableTestimony (unwittingOath unwittingFacts : Bool) : Bool := !unwittingFacts
abbrev slightSuffices (hiddenWritten slight : Bool) : Bool := hiddenWritten || !slight

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 9).take 2 = ["ודרב", "אסי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 0).take 5 = ["ואין", "חייבין", "על", "שגגתה", "גרידתא"]) ∧
    (liableTestimony o true = false ∧ liableTestimony o false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 28).take 6 = ["דכתיב", "ונעלם", "אפילו", "שגגתה", "כל", "דהו"]) ∧
    (slightSuffices false true = false ∧ slightSuffices true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.UnwittingOfTheTestimony
