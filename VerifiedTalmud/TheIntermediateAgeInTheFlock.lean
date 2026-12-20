import VerifiedTalmud.Catalog
/-! 47b:14. Model the palges as the interval described by the gloss. Count only the two endpoint classes as passing this age screen. This does not determine the age required by any further rule. For the reported inquiry to Rav Ḥisda or, on the alternate attribution, Rav Huna, compare a lamb with a palges while holding the earlier exclusions fixed. -/
namespace Talmud.TheIntermediateAgeInTheFlock
open Catalog

def words : List String := ["מן", "הצאן", "ולא", "הפלגס"]
def context47bp11 : List String := ["א\"ל", "והא", "את", "הוא", "דאמרת", "בעאי", "מיניה", "מרב", "חסדא", "ואמרי", "לה", "בעאי", "מיניה", "מרב", "הונא", "הביא", "שה", "מאפר", "ושחטו", "תמיד", "ביו\"ט", "מהו"]
def context47bp12 : List String := ["ואת", "אמרת", "לן", "(אמר", "לי)", "עלה", "שה", "ולא", "הבכור"]
def context47bp13 : List String := ["אחת", "ולא", "מעשר"]


inductive Age where
  | lamb | intermediate | ram
  deriving DecidableEq
def boundedAge (x : Age) := decide (x = .lamb ∨ x = .ram)
def survives (x : Age) (firstborn tithe : Bool) := boundedAge x && !firstborn && !tithe

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context47bp11.drop 7).take 2 = ["מרב", "חסדא"]) else
  if p = «rav-huna» then decide ((context47bp11.drop 13).take 2 = ["מרב", "הונא"]) else
  false

theorem gap (x : Age) :
    ((words.drop 2).take 2 = ["ולא", "הפלגס"]) ∧
    ((x ≠ .lamb ∧ boundedAge x = false) ↔ x = .intermediate) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem independentClause (f t : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (context47bp12.drop 6).take 3 = ["שה", "ולא", "הבכור"] ∧
     (context47bp13.drop 0).take 3 = ["אחת", "ולא", "מעשר"] ∧
     (words.drop 0).take 2 = ["מן", "הצאן"]) ∧
    (survives .lamb f t ≠ survives .intermediate f t ↔ f = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

end Talmud.TheIntermediateAgeInTheFlock
