import VerifiedTalmud.Catalog
/-! 69b:11. Rabba considers replanting grain already tithed. Conditional on tithing the increase, compare the entire resulting amount and only the increase, in common units. No rate or final ruling is assumed. In the follow-up to Abaye’s question the distinction concerns persistence of the seed. Measure old material still present. At zero the two candidate bases agree for all yields, leaving positive remainders untested. -/
namespace Talmud.RetithingReplantedGrain
open Catalog

def words : List String := ["בעי", "רבה", "לענין", "מעשר", "מאי", "היכי", "דמי", "כגון"]

def context69bp11 : List String := ["בעי", "רבה", "לענין", "מעשר", "מאי", "היכי", "דמי", "כגון"]
def context70ap2 : List String := ["אם", "תמצא", "לומר", "לא", "אזלינן", "בתר", "עיקר", "ותוספת", "בעי", "עשורי", "עיקר", "מאי", "אמר", "ליה", "אביי", "מאי", "שנא", "מכל", "חיטי", "ושערי", "דעלמא"]
def context70ap1 : List String := ["דאמדינהו", "ועשרינהו", "ושתלינהו", "והוסיפה", "להו"]
def context70ap3 : List String := ["אמר", "ליה", "דבר", "שזרעו", "כלה", "לא", "מיבעיא", "לי", "אלא", "כי", "קמיבעיא", "לי", "דבר", "שאין", "זרעו", "כלה", "מאי"]
def base (whole : Bool) (old increase : Nat) := if whole then old+increase else increase
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context69bp11.drop 0).take 2 = ["בעי", "רבה"]) else
  if p = «abaye» then decide ((context70ap2.drop 12).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (o n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 8 = ["בעי", "רבה", "לענין", "מעשר", "מאי", "היכי", "דמי", "כגון"]) ∧
    (((context70ap1.drop 0).take 5 = ["דאמדינהו", "ועשרינהו", "ושתלינהו", "והוסיפה", "להו"] ∧ (context70ap2.drop 7).take 5 = ["ותוספת", "בעי", "עשורי", "עיקר", "מאי"]) ∧ (base true o n - base false o n = o ∧ (base true o n = base false o n ↔ o = 0))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [base]

theorem consequence (o n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 3 = ["לענין", "מעשר", "מאי"]) ∧
    (((context70ap1.drop 0).take 5 = ["דאמדינהו", "ועשרינהו", "ושתלינהו", "והוסיפה", "להו"] ∧ (context70ap2.drop 7).take 5 = ["ותוספת", "בעי", "עשורי", "עיקר", "מאי"] ∧ (context70ap3.drop 12).take 5 = ["דבר", "שאין", "זרעו", "כלה", "מאי"]) ∧ (base true 0 n = base false 0 n ∧ (0 < o → base false o n < base true o n))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  constructor
  · simp [base]
  · intro h
    exact Nat.lt_add_of_pos_left h

end Talmud.RetithingReplantedGrain
