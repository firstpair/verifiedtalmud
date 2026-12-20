import VerifiedTalmud.Catalog
/-! 43b:10, 43b:11. The baraita distinguishes the objects consumed by fire from those covered by Pit. If it reports every additional liability and Pit is exempt here, omission would exclude a further payment by Fire. Let omission of this item be possible while retaining the stated distinction about objects. The same absence is compatible with either payment hypothesis, explaining why Rava can still ask. -/
namespace Talmud.AnOmissionAboutFire
open Catalog

def paragraph10 : List String := ["ואלא", "מהא", "דתניא", "חומר", "באש", "מבבור", "שהאש", "מועדת", "לאכול", "בין", "דבר", "הראוי", "לה", "בין", "דבר", "שאין", "ראוי", "לה", "מה", "שאין", "כן", "בבור", "ואילו", "שהאש", "משלמת", "שלא", "בכוונה", "דמים", "מה", "שאין", "כן", "בבור", "לא", "קתני"]
def paragraph11 : List String := ["דלמא", "תנא", "ושייר"]
def context43bp12 : List String := ["אלא", "רבא", "גופיה", "אבעויי", "מבעיא", "ליה", "אשו", "שלא", "בכוונה", "מי", "משלם", "דמים", "או", "לא"]
def context43bp7 : List String := ["ומנא", "ליה", "לרבא", "דלא", "משלם"]
def context43bp13 : List String := ["מי", "אמרינן", "גבי", "שור", "הוא", "דבכוונה", "משלם", "כופר", "שלא", "בכוונה", "משלם", "דמים", "אבל", "אשו", "דבכוונה", "לא", "משלם", "כופר", "שלא", "בכוונה", "נמי", "לא", "משלם", "דמים", "או", "דלמא", "כיון", "דגבי", "שורו", "שלא", "בכוונה", "אע\"ג", "דליכא", "כופר", "משלם", "דמים", "גבי", "אשו", "נמי", "אע\"ג", "דבכוונה", "לא", "משלם", "כופר", "שלא", "בכוונה", "מיהת", "משלם", "דמים"]
def words : List String := paragraph10 ++ paragraph11

def listed (allDifferences actualDifference : Bool) := allDifferences && actualDifference

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context43bp12.drop 0).take 6 = ["אלא", "רבא", "גופיה", "אבעויי", "מבעיא", "ליה"]) else
  false

theorem argument (payment : Bool) :
    (inPassage «rava» = true ∧
     (context43bp7.drop 0).take 5 = ["ומנא", "ליה", "לרבא", "דלא", "משלם"] ∧
     (words.drop 3).take 3 = ["חומר", "באש", "מבבור"] ∧
     (words.drop 22).take 12 = ["ואילו", "שהאש", "משלמת", "שלא", "בכוונה", "דמים", "מה", "שאין", "כן", "בבור", "לא", "קתני"]) ∧
    ((listed true payment = false ↔ payment = false) ∧ listed true true = true) := by
  refine ⟨by decide, ?_⟩
  cases payment <;> decide

theorem incomplete :
    (inPassage «rava» = true ∧
     (context43bp13.drop 36).take 8 = ["גבי", "אשו", "נמי", "אע\"ג", "דבכוונה", "לא", "משלם", "כופר"] ∧
     (words.drop 34).take 3 = ["דלמא", "תנא", "ושייר"]) ∧
    (listed false true = listed false false ∧ listed false true = false ∧ listed true true ≠ listed true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnOmissionAboutFire
