import VerifiedTalmud.Catalog
/-! 8a:21. The flags mark that Rabbi Yoḥanan ben Nuri compares the offerings to a sin offering and that the obligation is uncertain. Under the comparison, one offering could not exempt the rest. Same flags. One offering exempts all only for an uncertain obligation. -/
namespace Talmud.PappaOnYohananBenNurisComparison
open Catalog

def words : List String := ["א\"ל", "רב", "פפא", "אי", "ס\"ד", "ר'", "יוחנן", "בן", "נורי", "לחטאת", "מדמי", "להן", "אמאי", "של", "ספק", "תאמר", "על", "אחת", "מהן", "ותפטר", "אילו", "מאן", "דמחייב"]

abbrev oneExemptsAll (sinOfferingModel uncertain : Bool) : Bool := uncertain && !sinOfferingModel

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 6).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 9).take 3 = ["לחטאת", "מדמי", "להן"]) ∧
    (oneExemptsAll true u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s u : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 13).take 7 = ["של", "ספק", "תאמר", "על", "אחת", "מהן", "ותפטר"]) ∧
    (oneExemptsAll s u = true → u = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases u <;> decide

end Talmud.PappaOnYohananBenNurisComparison
