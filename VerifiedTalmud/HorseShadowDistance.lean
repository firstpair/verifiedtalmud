import VerifiedTalmud.Catalog
/-! 50a:9. Rabbi Yehoshua ben Levi in 50a:10 reads the expression through the casting of a shadow. Assume a constant pace for each interval in shadow. When no running time remains in the stated interval, the model adds no further distance at any pace. -/
namespace Talmud.HorseShadowDistance
open Catalog

def words : List String := ["(זכריה", "יד,", "כ)", "ביום", "ההוא", "יהיה", "על", "מצלות", "הסוס", "קדש", "לה'", "מאי", "מצלות", "הסוס"]

def context50ap10 : List String := ["א\"ר", "יהושע", "בן", "לוי", "עתיד", "הקב\"ה", "להוסיף", "על", "ירושלים", "עד", "שהסוס", "רץ", "ומציל"]
def distance (pace duration : Nat) := pace * duration
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((context50ap10.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (p t : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 11).take 3 = ["מאי", "מצלות", "הסוס"]) ∧
    (distance p (t+1) = distance p t + p) := by
  refine ⟨by decide, ?_⟩
  simp [distance, Nat.mul_add]

theorem consequence (p : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 6).take 3 = ["על", "מצלות", "הסוס"]) ∧
    (distance p 0 = 0) := by
  refine ⟨by decide, ?_⟩
  simp [distance]

end Talmud.HorseShadowDistance
