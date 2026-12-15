import VerifiedTalmud.Catalog
/-! 40b:1–2. Record the reported baths and mats in order. False denotes Nisan and true Tishrei. Restrict the model to the reported practices. Use the Tishrei-only premise for flowing water in the Euphrates here. -/
namespace Talmud.NisanBathsAndTishreiMats
open Catalog

def paragraph1 : List String := ["אלא", "פרת", "ביומי", "תשרי", "בלבד"]
def paragraph2 : List String := ["אבוה", "דשמואל", "עבד", "להון", "מקוואות", "לבנתיה", "ביומי", "ניסן", "ומפצי", "ביומי", "תשרי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev preparations (tishrei : Bool) := (!tishrei,tishrei)

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 5).take 2 = ["אבוה", "דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 0).take 5 = ["אלא", "פרת", "ביומי", "תשרי", "בלבד"] ∧
     (words.drop 5).take 11 = ["אבוה", "דשמואל", "עבד", "להון", "מקוואות", "לבנתיה", "ביומי", "ניסן", "ומפצי", "ביומי", "תשרי:"]) ∧
    (preparations false = (true,false) ∧ preparations true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 9).take 7 = ["מקוואות", "לבנתיה", "ביומי", "ניסן", "ומפצי", "ביומי", "תשרי:"]) ∧
    ((preparations t).2 = t ∧ (preparations t).1 ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NisanBathsAndTishreiMats
