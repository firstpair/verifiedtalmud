import VerifiedTalmud.Catalog
/-! 7b:26–27. The flags record the two candidate verbs, pouring water for Elijah and learning from him. Rabbi Yitzḥak suggests gathering ten for prayer. Assume Rav Naḥman is one of them. -/
namespace Talmud.ServiceAboveStudy
open Catalog

def paragraph26 : List String := ["וא\"ר", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "גדולה", "שמושה", "של", "תורה", "יותר", "מלמודה", "שנא'", "(מלכים", "ב", "ג,", "יא)", "פה", "אלישע", "בן", "שפט", "אשר", "יצק", "מים", "על", "ידי", "אליהו", "למד", "לא", "נאמר", "אלא", "יצק", "מלמד", "שגדולה", "שמושה", "יותר", "מלמודה:"]
def paragraph27 : List String := ["א\"ל", "רבי", "יצחק", "לרב", "נחמן", "מ\"ט", "לא", "אתי", "מר", "לבי", "כנישתא", "לצלויי", "אמר", "ליה", "לא", "יכילנא", "א\"ל", "לכנפי", "למר", "עשרה", "וליצלי", "אמר", "ליה", "טריחא", "לי", "מלתא", "ולימא", "ליה", "מר", "לשלוחא", "דצבורא", "בעידנא", "דמצלי", "צבורא", "ליתי", "ולודעיה", "למר"]

def words : List String := paragraph26 ++ paragraph27
abbrev verseSays (poured learned : Bool) := poured && !learned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 3 = ["שמעון", "בן", "יוחי"]) else
  if p = «elisha» then decide ((words.drop 19).take 1 = ["אלישע"]) else
  if p = «elijah» then decide ((words.drop 27).take 1 = ["אליהו"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 39).take 2 = ["רבי", "יצחק"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 41).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (p l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «elisha» = true ∧
     inPassage «elijah» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 28).take 5 = ["למד", "לא", "נאמר", "אלא", "יצק"]) ∧
    (verseSays p l = true ↔ p = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (m o : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «elisha» = true ∧
     inPassage «elijah» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 55).take 4 = ["לכנפי", "למר", "עשרה", "וליצלי"]) ∧
    (m = 1 → o + m = 10 → o = 9) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ServiceAboveStudy
