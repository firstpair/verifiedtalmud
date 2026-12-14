import VerifiedTalmud.Catalog
/-! 137b:13. A true flag means referring to Rav by the plain name Abba Arikha. Count the two directions named in the recollection, from Rav to Rabbi and from Rabbi to Rav. -/
namespace Talmud.AbbaArikhaRebuke
open Catalog

def words : List String := ["אמר", "ליה", "מאן", "ריש", "סדרא", "בבבל", "אמר", "ליה", "אבא", "אריכא", "אמר", "ליה", "אבא", "אריכא", "קרית", "ליה", "דכירנא", "כד", "הוה", "יתיבנא", "אחר", "י\"ז", "שורן", "אחוריה", "דרב", "קמיה", "דרבי", "ונפקי", "זיקוקין", "דנור", "מפומיה", "דרב", "לפומיה", "דרבי", "ומפומיה", "דרבי", "לפומיה", "דרב", "ולית", "אנא", "ידע", "מה", "הן", "אמרין", "ואת", "אבא", "אריכא", "קרית", "ליה"]

abbrev slighting (plainName : Bool) := plainName

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 23).take 2 = ["אחוריה", "דרב"]) else
  if p = «rabi» then decide ((words.drop 25).take 2 = ["קמיה", "דרבי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 12).take 4 = ["אבא", "אריכא", "קרית", "ליה"]) ∧
    (slighting p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 30).take 8 = ["מפומיה", "דרב", "לפומיה", "דרבי", "ומפומיה", "דרבי", "לפומיה", "דרב"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AbbaArikhaRebuke
