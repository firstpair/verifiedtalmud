import VerifiedTalmud.Catalog
/-! 6a:7–9. Yose HaGelili reads the donkey as separate. For the Sages the conjunction restores inclusion in the generalization. The Sages explain the actual interruption by different kinds of sanctity. Test Yose’s hypothetical wording for inclusion alone. -/
namespace Talmud.InterruptionAndRejoiningTheFirstbornList
open Catalog

def paragraph7 : List String := ["ורבי", "יוסי", "הגלילי", "פטר", "הפסיק", "הענין", "ורבנן", "וי\"ו", "הדר", "ערבי'", "קרא"]
def paragraph8 : List String := ["ור'", "יוסי", "הגלילי", "לא", "לכתוב", "לא", "וי\"ו", "ולא", "פטר"]
def paragraph9 : List String := ["ורבנן", "איידי", "דהא", "קדושת", "דמים", "והא", "קדושת", "הגוף", "פסיק", "להו", "והדר", "עריב", "להו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev included (sages interruption conjunction : Bool) := !interruption || (sages && conjunction)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 6 = ["ורבי", "יוסי", "הגלילי", "פטר", "הפסיק", "הענין"] ∧
     (words.drop 6).take 5 = ["ורבנן", "וי\"ו", "הדר", "ערבי'", "קרא"]) ∧
    (included false true true = false ∧ included true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 14).take 6 = ["לא", "לכתוב", "לא", "וי\"ו", "ולא", "פטר"] ∧
     (words.drop 23).take 10 = ["קדושת", "דמים", "והא", "קדושת", "הגוף", "פסיק", "להו", "והדר", "עריב", "להו"]) ∧
    (included s false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.InterruptionAndRejoiningTheFirstbornList
