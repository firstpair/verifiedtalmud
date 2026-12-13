import VerifiedTalmud.Catalog
/-! 32b:13. For the proposed analogy take side-by-side placement as common and formation of a roof as the stated exception. Only without that exception does the placement pass the modeled test. Hold the fact of adjacent placement fixed and change the roof condition. The two cases separate only when that shared premise holds. -/
namespace Talmud.NahmanAndRabbahOnSupportingThePot
open Catalog

def words : List String := ["ואין", "מקיפין", "שתי", "חביות:", "אמר", "רב", "נחמן", "אבנים", "של", "בית", "הכסא", "מותר", "לצדדן", "ביום", "טוב", "איתיביה", "רבה", "לרב", "נחמן", "אין", "מקיפין", "שתי", "חביות", "לשפות", "עליהן", "את", "הקדרה", "אמר", "ליה", "שאני", "התם", "משום", "דקא", "עביד", "אהלא"]

def distinguished (sideBySide createsRoof : Bool) := sideBySide && !createsRoof

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 16).take 1 = ["רבה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 4 = ["מותר", "לצדדן", "ביום", "טוב"] ∧
     (words.drop 19).take 4 = ["אין", "מקיפין", "שתי", "חביות"] ∧
     (words.drop 31).take 4 = ["משום", "דקא", "עביד", "אהלא"]) ∧
    (distinguished true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 23).take 4 = ["לשפות", "עליהן", "את", "הקדרה"] ∧
     (words.drop 29).take 2 = ["שאני", "התם"] ∧
     (words.drop 31).take 4 = ["משום", "דקא", "עביד", "אהלא"]) ∧
    (distinguished s true ≠ distinguished s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NahmanAndRabbahOnSupportingThePot
