import VerifiedTalmud.Catalog
/-! 43b:23–26. The second flag is the method that takes the measure, too, from the creeping animal; the other method leaves the measure as it is for the one who emits, any amount. Some taught as Rav Pappa and some as Rav Huna son of Rav Natan, who takes the inclusion from the verse on semen itself. -/
namespace Talmud.InferAndInferAgain
open Catalog

def paragraph23 : List String := ["למ\"ד", "דון", "מינה", "ומינה", "מה", "שרץ", "בנגיעה", "אף", "שכבת", "זרע", "בנגיעה", "ומינה", "מה", "שרץ", "בכעדשה", "אף", "ש\"ז", "בכעדשה"]
def paragraph24 : List String := ["ולמ\"ד", "דון", "מינה", "ואוקי", "באתרא", "מה", "שרץ", "בנגיעה", "אף", "ש\"ז", "בנגיעה", "ואוקי", "באתרא", "מה", "ש\"ז", "לרואה", "במשהו", "אף", "לנוגע", "במשהו"]
def paragraph25 : List String := ["א\"ל", "רב", "הונא", "בריה", "דרב", "נתן", "לרב", "פפא", "ממאי", "דמאו", "איש", "דשרץ", "קמרבי", "ליה", "דילמא", "מאו", "איש", "אשר", "תצא", "ממנו", "שכבת", "זרע", "קמרבי", "ליה", "ודכ\"ע", "דון", "מינה", "ומינה"]
def paragraph26 : List String := ["שיילינהו", "לתנאי", "איכא", "דתני", "כרב", "פפא", "ואיכא", "דתני", "כרב", "הונא", "בריה", "דרב", "נתן"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26
abbrev lentilNeeded (byContact inferMeasureToo : Bool) := byContact && inferMeasureToo
def side (first : Bool) : Person := if first then «rav-pappa» else «rav-huna-b-rav-natan»

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 39).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  if p = «rav-pappa» then decide ((words.drop 44).take 2 = ["לרב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 12).take 4 = ["מה", "שרץ", "בכעדשה", "אף"]) ∧
    (lentilNeeded true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 68).take 4 = ["איכא", "דתני", "כרב", "פפא"]) ∧
    (side true = «rav-pappa» ∧ side false = «rav-huna-b-rav-natan») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InferAndInferAgain
