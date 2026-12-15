import VerifiedTalmud.Catalog
/-! 28a:7–10. Model the first two readings for ordinary clover. The source’s food classifications serve as premises. Use the proposed special variety as independently suitable and hold the ordinary sample before hardening. -/
namespace Talmud.CloverAndEligibilityForOthers
open Catalog

def paragraph7 : List String := ["ובגודגדניות", "מי", "מערבין", "והתניא", "גודגדניות", "מרובי", "בנים", "יאכלו", "חשוכי", "בנים", "לא", "יאכלו", "ואם", "הוקשו", "לזרע", "אף", "מרובי", "בנים", "לא", "יאכלו"]
def paragraph8 : List String := ["תרגמא", "אשלא", "הוקשו", "לזרע", "ומרובי", "בנים"]
def paragraph9 : List String := ["ואיבעית", "אימא", "לעולם", "לחשוכי", "בנים", "דהא", "חזו", "למרובי", "בנים", "מי", "לא", "תנן", "מערבין", "לנזיר", "ביין", "ולישראל", "בתרומה", "אלמא", "אע\"ג", "דלא", "חזי", "להאי", "חזי", "להאי", "הכא", "נמי", "אע\"ג", "דלא", "חזי", "להאי", "חזי", "להאי"]
def paragraph10 : List String := ["ואיבעית", "אימא", "כי", "קאמר", "רב", "בהנדקוקי", "מדאי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev usable (othersCount soft personallyFit : Bool) := soft && (personallyFit || othersCount)
abbrev alternative (median soft personal : Bool) := median || usable false soft personal

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 62).take 1 = ["רב"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 12).take 8 = ["ואם", "הוקשו", "לזרע", "אף", "מרובי", "בנים", "לא", "יאכלו"] ∧
     (words.drop 20).take 6 = ["תרגמא", "אשלא", "הוקשו", "לזרע", "ומרובי", "בנים"] ∧
     (words.drop 31).take 4 = ["דהא", "חזו", "למרובי", "בנים"]) ∧
    (usable true s p ≠ usable false s p ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 44).take 6 = ["אע\"ג", "דלא", "חזי", "להאי", "חזי", "להאי"] ∧
     (words.drop 60).take 5 = ["כי", "קאמר", "רב", "בהנדקוקי", "מדאי"]) ∧
    (alternative true true p = usable true true p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CloverAndEligibilityForOthers
