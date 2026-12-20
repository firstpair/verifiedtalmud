import VerifiedTalmud.Catalog
/-! 59b:13. Rabba bar Rav Huna’s question to Rabbi Yoḥanan requires separating nonabsorption from recoverability. For removable material both possible rules predict the same leniency, regardless of absorption. The answer allows two grounds. Only material that is neither recoverable nor absorbed separates a recoverability-only rule from the disjunction. The objection alone does not decide which rule is final. -/
namespace Talmud.PowderedFrankincenseAndTwoReasons
open Catalog

def words : List String := ["תא", "שמע", "מכשיר", "אני", "בלבונה", "שאפשר", "ללוקטה", "הכא", "נמי", "חדא", "ועוד", "קא", "אמר"]
def context59bp10 : List String := ["בעא", "רבה", "בר", "רב", "הונא", "מרבי", "יוחנן", "נתן", "עליה", "לבונה", "שחוקה", "מהו", "משום", "דאפשר", "ללקטה", "והא", "לא", "אפשר", "ללקטה", "או", "דילמא", "משום", "דלא", "מיבלעא", "והא", "נמי", "לא", "מיבלעא"]
def context59bp12 : List String := ["דלמא", "חדא", "ועוד", "קאמר", "חדא", "דלא", "מיבלעא", "ועוד", "ילקטנה"]


def lenient (recognizesOther removable absorbed : Bool) :=
  removable || (recognizesOther && !absorbed)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((context59bp10.drop 1).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context59bp10.drop 5).take 2 = ["מרבי", "יוחנן"]) else
  false

theorem inconclusive (a : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context59bp12.drop 4).take 5 = ["חדא", "דלא", "מיבלעא", "ועוד", "ילקטנה"] ∧
     (words.drop 2).take 5 = ["מכשיר", "אני", "בלבונה", "שאפשר", "ללוקטה"]) ∧
    (lenient true true a = lenient false true a ∧ lenient false true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem powder (r a : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context59bp10.drop 9).take 3 = ["לבונה", "שחוקה", "מהו"] ∧
     (context59bp12.drop 4).take 5 = ["חדא", "דלא", "מיבלעא", "ועוד", "ילקטנה"] ∧
     (words.drop 7).take 6 = ["הכא", "נמי", "חדא", "ועוד", "קא", "אמר"]) ∧
    (lenient true r a ≠ lenient false r a ↔ r = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

end Talmud.PowderedFrankincenseAndTwoReasons
