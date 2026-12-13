import VerifiedTalmud.Catalog
/-! 64b:2–3. Model a change of viewpoint as reversing the right and left labels. A fixed western route receives opposite labels exactly when the frames differ. Reversing both route and frame preserves the relative label. With opposite frames, a matching label forces opposite routes. This is a coordinate model of Rava’s distinction. -/
namespace Talmud.RavaAndTwoFramesOfDirection
open Catalog

def paragraph2 : List String := ["ת\"ר", "כל", "העולין", "למזבח", "עולין", "דרך", "ימין", "ויורדין", "דרך", "שמאל", "עולין", "דרך", "מזרח", "ויורדין", "דרך", "מערב", "חוץ", "מן", "העולה", "לשלשה", "דברים", "הללו", "שעולים", "דרך", "מערב", "ויורדין", "דרך", "מערב", "עולין", "דרך", "ימין", "ויורדין", "דרך", "ימין"]
def paragraph3 : List String := ["דרך", "ימין", "דרך", "שמאל", "הוא", "אמר", "רבינא", "תני", "שמאל", "רבא", "אמר", "מאי", "ימין", "ימין", "דמזבח", "ומאי", "שמאל", "שמאל", "דגברא"]

def words : List String := paragraph2 ++ paragraph3
def relativeRight (west reversed : Bool) := west == reversed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 43).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 6 = ["שעולים", "דרך", "מערב", "ויורדין", "דרך", "מערב"] ∧
     (words.drop 47).take 6 = ["ימין", "דמזבח", "ומאי", "שמאל", "שמאל", "דגברא"]) ∧
    (relativeRight true a ≠ relativeRight true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (x y f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 6 = ["עולין", "דרך", "מזרח", "ויורדין", "דרך", "מערב"] ∧
     (words.drop 47).take 2 = ["ימין", "דמזבח"] ∧
     (words.drop 51).take 2 = ["שמאל", "דגברא"]) ∧
    (relativeRight x f = relativeRight y (!f) ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> cases f <;> decide

end Talmud.RavaAndTwoFramesOfDirection
