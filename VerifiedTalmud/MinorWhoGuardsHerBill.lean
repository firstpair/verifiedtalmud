import VerifiedTalmud.Catalog
/-! 64b:5–6. The first flag marks a living father, the second the Rabbis’ view. The Rabbis: the Torah gave her an additional hand; Rabbi Yehuda: where her father is, her hand counts for nothing. The first flag marks a minor, the second that she can guard her bill. A minor who knows how to guard it can be divorced; one who does not cannot. -/
namespace Talmud.MinorWhoGuardsHerBill
open Catalog

def paragraph5 : List String := ["גמ׳", "במאי", "קמיפלגי", "רבנן", "סברי", "ידא", "יתירתא", "זכי", "לה", "רחמנא", "ורבי", "יהודה", "סבר", "במקום", "אביה", "יד", "דילה", "לאו", "כלום", "היא:"]
def paragraph6 : List String := ["וכל", "שאינה", "יכולה", "לשמור", "את", "גיטה:", "ת\"ר", "קטנה", "היודעת", "לשמור", "את", "גיטה", "מתגרשת", "ושאינה", "יודעת", "לשמור", "את", "גיטה", "אינה", "מתגרשת", "ואיזו", "היא", "קטנה", "יודעת", "לשמור", "את", "גיטה", "כל", "שמשמרת", "גיטה", "ודבר", "אחר"]

def words : List String := paragraph5 ++ paragraph6
abbrev herHandValid (fatherAlive rabbisView : Bool) := !fatherAlive || rabbisView
abbrev canBeDivorced (minor guards : Bool) := !minor || guards

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 3 = ["ורבי", "יהודה", "סבר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["ידא", "יתירתא", "זכי", "לה", "רחמנא"]) ∧
    (herHandValid true true = true ∧ herHandValid true false = false ∧ herHandValid false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 6 = ["קטנה", "היודעת", "לשמור", "את", "גיטה", "מתגרשת"]) ∧
    (canBeDivorced true true = true ∧ canBeDivorced true false = false ∧ canBeDivorced false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MinorWhoGuardsHerBill
