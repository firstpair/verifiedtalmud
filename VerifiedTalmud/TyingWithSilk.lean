import VerifiedTalmud.Catalog
/-! 31b:5–6. The first flag marks the view that tying disgraces the offering, the second a rope of silk or gold. On the view that it follows the ways of the nations, tying is forbidden whatever the material. Which of Rav Huna and Rav Ḥisda holds which view is not stated. The flags are as above. Tying with silk or a gold rope is no disgrace, so on that view it is allowed; with ordinary rope both views forbid it. -/
namespace Talmud.TyingWithSilk
open Catalog

def paragraph5 : List String := ["לא", "היו", "כופתין", "את", "הטלה", "מאי", "טעמא", "רב", "הונא", "ורב", "חסדא", "חד", "אמר", "משום", "בזיון", "קדשים", "וחד", "אמר", "משום", "דמהלך", "בחוקי", "העמים"]
def paragraph6 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דכפתיה", "בשיראי", "אי", "נמי", "בהוצא", "דדהבא"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbiddenTie (disgraceView fineMaterial : Bool) : Bool := if disgraceView then !fineMaterial else true

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 4 = ["רב", "הונא", "ורב", "חסדא"]) else
  if p = «rav-chisda» then decide ((words.drop 9).take 2 = ["ורב", "חסדא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 16).take 6 = ["וחד", "אמר", "משום", "דמהלך", "בחוקי", "העמים"]) ∧
    (forbiddenTie false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 24).take 4 = ["איכא", "בינייהו", "דכפתיה", "בשיראי"]) ∧
    (forbiddenTie true true = false ∧ forbiddenTie true false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TyingWithSilk
