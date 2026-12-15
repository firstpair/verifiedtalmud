import VerifiedTalmud.Catalog
/-! 19a:8–9. The first flag says the extension has three walls, the second that its shade exceeds its sun. Ulla explains it as reeds extending behind the sukka, which count as a sukka when the conditions are met. The case is one where there is: three walls, the minimum area and more shade than sun. -/
namespace Talmud.RoofingThatExtendsBehindTheSukka
open Catalog

def paragraph8 : List String := ["תנא", "פסל", "היוצא", "מן", "הסוכה", "נידון", "כסוכה", "מאי", "פסל", "היוצא", "מן", "הסוכה", "אמר", "עולא", "קנים", "היוצאים", "לאחורי", "סוכה"]
def paragraph9 : List String := ["והא", "בעינן", "שלש", "דפנות", "בדאיכא", "והא", "בעינן", "הכשר", "סוכה", "בדאיכא", "והא", "בעינן", "צלתה", "מרובה", "מחמתה", "בדאיכא"]

def words : List String := paragraph8 ++ paragraph9
abbrev fitExtension (threeWalls shadeExceedsSun : Bool) : Bool := threeWalls && shadeExceedsSun

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 13).take 1 = ["עולא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 1).take 6 = ["פסל", "היוצא", "מן", "הסוכה", "נידון", "כסוכה"]) ∧
    (fitExtension true true = true ∧ fitExtension false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 28).take 6 = ["והא", "בעינן", "צלתה", "מרובה", "מחמתה", "בדאיכא"]) ∧
    (fitExtension w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RoofingThatExtendsBehindTheSukka
