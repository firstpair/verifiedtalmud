import VerifiedTalmud.Catalog
/-! 60a:14. The cited rule bars full restitching. Other forms of joining fabric are outside the comparison. The extra expression for torn pieces at 60a:15 is read as permanence. No number of elapsed days removes this restriction. -/
namespace Talmud.TearRemainsUnmended
open Catalog

def words : List String := ["לא", "מאחין:", "מנלן"]

def context60ap15 : List String := ["א\"ר", "אבהו", "אתיא", "קריעה", "קריעה", "כתיב", "הכא", "קרועי", "בגדים", "וכתיב", "התם", "(מלכים", "ב", "ב,", "יב)", "ואלישע", "רואה", "והוא", "מצעק", "אבי", "אבי", "רכב", "ישראל", "ופרשיו", "ולא", "ראהו", "עוד", "ויחזק", "בבגדיו", "ויקרעם", "לשנים", "קרעים", "ממשמע", "שנאמר", "ויקרעם", "לשנים", "איני", "יודע", "שהן", "קרעים", "ומה", "ת\"ל", "קרעים", "מלמד", "שהן", "קרועים", "לעולם"]
def mayFullyMend (permanent : Bool) (_daysElapsed : Nat) := !permanent
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context60ap15.drop 0).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 2 = ["לא", "מאחין:"]) ∧
    (mayFullyMend true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 1 = ["מנלן"]) ∧
    (mayFullyMend true n = false) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.TearRemainsUnmended
