import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:20–21. Count the answers he received. The officer in charge of bills of divorce required it, and Rabbi Ami and Rabbi Asi did not. The flag records adopting the new stringency. Earlier bills were written without it, so adopting it would cast doubt on them. -/
namespace Talmud.BarHedyaBringsAGet
open Catalog

def paragraph20 : List String := ["בר", "הדיא", "בעי", "לאתויי", "גיטא", "אתא", "לקמיה", "דרבי", "אחי", "דהוה", "ממונה", "אגיטי", "א\"ל", "צריך", "אתה", "לעמוד", "על", "כל", "אות", "ואות", "אתא", "לקמיה", "דרבי", "אמי", "ור'", "אסי", "אמרי", "ליה", "לא", "צריכת"]
def paragraph21 : List String := ["וכי", "תימא", "אעביד", "לחומרא", "נמצא", "אתה", "מוציא", "לעז", "על", "גיטין", "הראשונים"]

def words : List String := paragraph20 ++ paragraph21
abbrev castsDoubt (newStringency : Bool) := newStringency

def inPassage (p : Person) : Bool :=
  if p = «bar-hedya» then decide ((words.drop 0).take 2 = ["בר", "הדיא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 23).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 25).take 1 = ["אסי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-ahai-gittin-officer» then decide ((paragraph20.drop 7).take 2 = ["דרבי", "אחי"]) else
  false

theorem textualCase (strict lenient : Nat) :
    (participant «rabbi-ahai-gittin-officer» = true) ∧
    ((inPassage «bar-hedya» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 13).take 7 = ["צריך", "אתה", "לעמוד", "על", "כל", "אות", "ואות"] ∧
     (words.drop 26).take 4 = ["אמרי", "ליה", "לא", "צריכת"]) ∧
    (strict + lenient = 3 → strict = 1 → lenient = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (participant «rabbi-ahai-gittin-officer» = true) ∧
    ((inPassage «bar-hedya» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 34).take 7 = ["נמצא", "אתה", "מוציא", "לעז", "על", "גיטין", "הראשונים"]) ∧
    (castsDoubt s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BarHedyaBringsAGet
