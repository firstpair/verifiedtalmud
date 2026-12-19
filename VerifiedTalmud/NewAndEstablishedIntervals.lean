import VerifiedTalmud.Catalog
/-! 64a:11, 64a:15. In Rav Pappa’s distinction a first change prompts concern even outside the period in question. This concerns the passage’s legal categories, without inferring that a new regular interval has been established. Assume the established twenty-day interval and the baraita’s intervening change. Compare concern for thirty before and after thirty is missed and twenty recurs. No other sequence is adjudicated. -/
namespace Talmud.NewAndEstablishedIntervals
open Catalog

def paragraph11 : List String := ["אי", "מהתם", "ה\"א", "ה\"מ", "היכא", "דקיימא", "בתוך", "ימי", "נדתה", "אבל", "היכא", "דלא", "קיימא", "בתוך", "ימי", "נדתה", "אימא", "לא", "קמ\"ל"]
def paragraph15 : List String := ["הגיע", "יום", "שלשים", "וראתה", "הגיע", "יום", "עשרים", "ולא", "ראתה", "והגיע", "יום", "שלשים", "ולא", "ראתה", "והגיע", "יום", "עשרים", "וראתה", "הותר", "יום", "שלשים"]

def words : List String := paragraph11 ++ paragraph15
def context64ap9 : List String := ["שאין", "האשה", "קובעת", "לה", "וסת", "עד", "שתקבענה", "וכו'", "א\"ר", "פפא", "לא", "אמרן", "אלא", "למקבעה", "אבל", "למיחש", "לה", "בחדא", "זימנא", "חיישא"]
def context64ap14 : List String := ["תניא", "כותיה", "דרב", "פפא", "היתה", "למודה", "להיות", "רואה", "יום", "עשרים", "ושינתה", "ליום", "שלשים", "זה", "וזה", "אסורין", "הגיע", "יום", "עשרים", "ולא", "ראתה", "מותרת", "לשמש", "עד", "יום", "שלשים", "וחוששת", "ליום", "שלשים"]
def concern (seen _within : Bool) := seen
def retainNew (newAgain oldReturns : Bool) := newAgain || !oldReturns
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context64ap9.drop 8).take 2 = ["א\"ר", "פפא"]) else
  false

theorem singleChange (within : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 10 = ["אבל", "היכא", "דלא", "קיימא", "בתוך", "ימי", "נדתה", "אימא", "לא", "קמ\"ל"]) ∧
    (concern true within = true ∧ concern false within = false) := by
  refine ⟨by decide, ?_⟩
  cases within <;> decide

theorem oldIntervalReturns  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 28).take 12 = ["והגיע", "יום", "שלשים", "ולא", "ראתה", "והגיע", "יום", "עשרים", "וראתה", "הותר", "יום", "שלשים"]) ∧
    (((context64ap14.drop 10).take 6 = ["ושינתה", "ליום", "שלשים", "זה", "וזה", "אסורין"]) ∧ (retainNew true false = true ∧ retainNew false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewAndEstablishedIntervals
