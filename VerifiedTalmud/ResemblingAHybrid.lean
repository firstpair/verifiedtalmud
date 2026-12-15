import VerifiedTalmud.Catalog
/-! 12a:14–16. The first flag marks a ewe as mother, the second an offspring that looks like a goat; with both, the animal resembles another species and the Rabbis treat it like a hybrid, though its father is a sheep. “The firstborn of an ox” requires that the mother be an ox (first flag) and its firstborn an ox (second flag); an offspring of another appearance already has no firstborn status from the verse. -/
namespace Talmud.ResemblingAHybrid
open Catalog

def paragraph14 : List String := ["ת\"ש", "דתני", "רבה", "בר", "שמואל", "איזהו", "כלאים", "רחל", "שילדה", "מין", "עז", "ואביו", "שה", "אביו", "שה", "כלאים", "הוא", "נדמה", "הוא", "אלא", "איזהו", "דמי", "לכלאים", "דשויוה", "רבנן", "כי", "כלאים", "רחל", "שילדה", "מין", "עז", "ואביו", "שה"]
def paragraph15 : List String := ["למאי", "אי", "לקדשים", "מהיכא", "דממעט", "כלאים", "מהתם", "ממעט", "נדמה", "דתניא", "(ויקרא", "כב,", "כז)", "שור", "או", "כשב", "פרט", "לכלאים", "או", "עז", "פרט", "לנדמה"]
def paragraph16 : List String := ["אי", "לבכור", "(במדבר", "יח,", "יז)", "אך", "בכור", "שור", "אמר", "רחמנא", "עד", "שיהא", "הוא", "שור", "ובכורו", "שור"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev treatedAsHybrid (eweMother goatLikeOffspring : Bool) := eweMother && goatLikeOffspring
abbrev firstbornStatus (motherOx offspringOx : Bool) := motherOx && offspringOx

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 1).take 4 = ["דתני", "רבה", "בר", "שמואל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 7).take 6 = ["רחל", "שילדה", "מין", "עז", "ואביו", "שה"]) ∧
    (treatedAsHybrid true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (m o : Bool) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 65).take 6 = ["עד", "שיהא", "הוא", "שור", "ובכורו", "שור"]) ∧
    (firstbornStatus m o = true → o = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> decide

end Talmud.ResemblingAHybrid
