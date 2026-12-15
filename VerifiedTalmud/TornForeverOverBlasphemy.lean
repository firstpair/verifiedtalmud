import VerifiedTalmud.Catalog
/-! 60a:15–16. The first flag marks a tear for blasphemy, the second a full stitching. Rabbi Abbahu derives from Elisha’s tearing at Elijah’s ascent that such tears stay torn forever and may only be partly sewn. The first flag marks having heard the blasphemy (directly or from one who heard it), the second having already torn. The witnesses tore when they heard it, so they need not tear again. -/
namespace Talmud.TornForeverOverBlasphemy
open Catalog

def paragraph15 : List String := ["א\"ר", "אבהו", "אתיא", "קריעה", "קריעה", "כתיב", "הכא", "קרועי", "בגדים", "וכתיב", "התם", "(מלכים", "ב", "ב,", "יב)", "ואלישע", "רואה", "והוא", "מצעק", "אבי", "אבי", "רכב", "ישראל", "ופרשיו", "ולא", "ראהו", "עוד", "ויחזק", "בבגדיו", "ויקרעם", "לשנים", "קרעים", "ממשמע", "שנאמר", "ויקרעם", "לשנים", "איני", "יודע", "שהן", "קרעים", "ומה", "ת\"ל", "קרעים", "מלמד", "שהן", "קרועים", "לעולם"]
def paragraph16 : List String := ["ת\"ר", "אחד", "השומע", "ואחד", "שומע", "מפי", "שומע", "חייב", "לקרוע", "והעדים", "אין", "חייבין", "לקרוע", "שכבר", "קרעו", "בשעה", "ששמעו"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayFullyMend (forBlasphemy fullStitch : Bool) : Bool := !(forBlasphemy && fullStitch)
abbrev mustTear (heard alreadyTore : Bool) : Bool := heard && !alreadyTore

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["א\"ר", "אבהו"]) else
  if p = «elisha» then decide ((words.drop 15).take 1 = ["ואלישע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 43).take 4 = ["מלמד", "שהן", "קרועים", "לעולם"]) ∧
    (mayFullyMend true s = !s ∧ mayFullyMend false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 56).take 8 = ["והעדים", "אין", "חייבין", "לקרוע", "שכבר", "קרעו", "בשעה", "ששמעו"]) ∧
    (mustTear true true = false ∧ mustTear h false = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TornForeverOverBlasphemy
