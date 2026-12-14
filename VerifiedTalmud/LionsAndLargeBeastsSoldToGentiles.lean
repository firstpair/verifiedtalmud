import VerifiedTalmud.Catalog
/-! 16b:5–7. The first flag says the beast can injure the public, the second that it does labor. Sale is allowed only when neither holds, which refutes Rav Ḥanan bar Rava, who permitted large beasts. Rav Naḥman had doubted that a lion counts as a large beast. The first flag says the beast is a lion, the second that it does labor. An ordinary lion is useless for labor, so the reason forbidding working animals does not apply to it. -/
namespace Talmud.LionsAndLargeBeastsSoldToGentiles
open Catalog

def paragraph5 : List String := ["מתקיף", "לה", "רב", "נחמן", "מאן", "לימא", "לן", "דארי", "חיה", "גסה", "היא", "דלמא", "חיה", "דקה", "היא"]
def paragraph6 : List String := ["רב", "אשי", "דייק", "מתניתין", "ומותיב", "תיובתא", "תנן", "אין", "מוכרין", "להן", "דובים", "ואריות", "ולא", "כל", "דבר", "שיש", "בו", "נזק", "לרבים", "טעמא", "דאית", "ביה", "נזק", "הא", "לית", "ביה", "נזק", "מוכרין"]
def paragraph7 : List String := ["וטעמא", "ארי", "דסתם", "ארי", "שבור", "הוא", "אצל", "מלאכה", "אבל", "מידי", "אחרינא", "דעביד", "מלאכה", "לא", "תיובתא", "דרב", "חנן", "בר", "רבא", "תיובתא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev saleAllowed (harmsPublic doesLabor : Bool) := !harmsPublic && !doesLabor
abbrev lionExcluded (isLion doesLabor : Bool) := isLion && !doesLabor

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "נחמן"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 4 = ["רב", "אשי", "דייק", "מתניתין"]) else
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 58).take 4 = ["דרב", "חנן", "בר", "רבא"]) else
  false

theorem textualCase (h l : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 34).take 9 = ["טעמא", "דאית", "ביה", "נזק", "הא", "לית", "ביה", "נזק", "מוכרין"]) ∧
    (saleAllowed h l = true ↔ h = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (i l : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 45).take 6 = ["דסתם", "ארי", "שבור", "הוא", "אצל", "מלאכה"]) ∧
    (lionExcluded i l = true ↔ i = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases l <;> decide

end Talmud.LionsAndLargeBeastsSoldToGentiles
