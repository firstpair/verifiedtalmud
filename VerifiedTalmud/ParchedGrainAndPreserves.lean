import VerifiedTalmud.Catalog
/-! 38b:17–18. The verse names parched grain twice, once after flour and once after lentils. A true flag means wine is known to have been added, not merely customary. Levi, mentioned beside Shmuel’s father, is not named in the model. -/
namespace Talmud.ParchedGrainAndPreserves
open Catalog

def paragraph17 : List String := ["אמר", "רב", "תרי", "מיני", "שתיתאה", "שדר", "ברזילי", "הגלעדי", "לדוד", "דכתיב", "(שמואל", "ב", "יז,", "כח)", "משכב", "וספות", "וכלי", "יוצר", "חטים", "ושעורים", "וקמח", "וקלי", "ופול", "ועדשים", "וקלי", "והשתא", "הוא", "דקא", "מפקי", "צני", "צני", "לשוקי", "דנהרדעא", "ולית", "דחייש", "להא", "דאבוה", "דשמואל", "ולוי:"]
def paragraph18 : List String := ["וכבשין", "שדרכן", "לתת", "בתוכן", "יין:", "אמר", "חזקיה", "לא", "שנו", "אלא", "שדרכן", "אבל", "בידוע", "אסור", "אפילו", "בהנאה", "ומ\"ש", "ממורייס", "דשרו", "רבנן", "בהנאה", "התם", "לעבורי", "זוהמא", "הכא", "למתוקי", "טעמא"]

def words : List String := paragraph17 ++ paragraph18
abbrev benefitAllowed (wineKnown : Bool) := !wineKnown

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "תרי"]) else
  if p = «barzilai-the-giladi» then decide ((words.drop 6).take 2 = ["ברזילי", "הגלעדי"]) else
  if p = «king-david» then decide ((words.drop 8).take 1 = ["לדוד"]) else
  if p = «avuha-di-shmuel» then decide ((words.drop 36).take 2 = ["דאבוה", "דשמואל"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 44).take 2 = ["אמר", "חזקיה"]) else
  false

theorem textualCase (first second : Nat) :
    (inPassage «rav» = true ∧
     inPassage «barzilai-the-giladi» = true ∧
     inPassage «king-david» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 2).take 3 = ["תרי", "מיני", "שתיתאה"]) ∧
    (first = 1 → second = 1 → first + second = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «barzilai-the-giladi» = true ∧
     inPassage «king-david» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 50).take 5 = ["אבל", "בידוע", "אסור", "אפילו", "בהנאה"]) ∧
    (benefitAllowed k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ParchedGrainAndPreserves
