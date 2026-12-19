import VerifiedTalmud.Catalog
/-! 42b:10. Rav Yosef’s list at 42b:11 divides the mixture equally among grain, safflower and salt. Use one common unit. Read the replacement in 42b:12 as changing the grain alone, leaving the two other thirds fixed. -/
namespace Talmud.ZitomThirdsAndGrain
open Catalog

def words : List String := ["וזיתום", "המצרי", "וכו':", "מאי", "זיתום", "המצרי"]

def context42bp11 : List String := ["תנא", "רב", "יוסף", "תלתא", "שערי", "תלתא", "קורטמי", "ותלתא", "מלחא"]
def context42bp12 : List String := ["רב", "פפא", "מפיק", "שערי", "ומעייל", "חיטי", "וסימניך", "סיסני"]
inductive Grain where
  | barley | wheat
  deriving DecidableEq
def grain (pappa : Bool) := if pappa then Grain.wheat else Grain.barley
def quantity (third : Nat) := third + third + third
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context42bp11.drop 0).take 3 = ["תנא", "רב", "יוסף"]) else
  if p = «rav-pappa» then decide ((context42bp12.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["וזיתום", "המצרי", "וכו':"]) ∧
    (((context42bp11.drop 3).take 6 = ["תלתא", "שערי", "תלתא", "קורטמי", "ותלתא", "מלחא"] ∧ (context42bp12.drop 2).take 4 = ["מפיק", "שערי", "ומעייל", "חיטי"]) ∧ (quantity n = 3*n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold quantity
  omega

theorem consequence (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 3).take 3 = ["מאי", "זיתום", "המצרי"]) ∧
    (((context42bp11.drop 3).take 6 = ["תלתא", "שערי", "תלתא", "קורטמי", "ותלתא", "מלחא"] ∧ (context42bp12.drop 2).take 4 = ["מפיק", "שערי", "ומעייל", "חיטי"]) ∧ ((grain p = .wheat ↔ p = true) ∧ grain p ≠ grain (!p))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ZitomThirdsAndGrain
