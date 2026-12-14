import VerifiedTalmud.Catalog
/-! 142b:6–7. A true flag selects Shmuel’s statement and a false flag the one Rabbi Yitzḥak reports from Rabbi Yoḥanan. The paragraph closes by ruling that the fetus does not acquire. The model compares the views only. -/
namespace Talmud.TransferToFetus
open Catalog

def paragraph6 : List String := ["אמר", "רבי", "יצחק", "אמר", "רבי", "יוחנן", "המזכה", "לעובר", "לא", "קנה", "ואם", "תאמר", "משנתינו", "הואיל", "ודעתו", "של", "אדם", "קרובה", "אצל", "בנו"]
def paragraph7 : List String := ["אמר", "ליה", "שמואל", "לרב", "חנא", "בגדתאה", "פוק", "אייתי", "לי", "בי", "עשרה", "ואימר", "לך", "באפייהו", "המזכה", "לעובר", "קנה", "והלכתא", "המזכה", "לעובר", "לא", "קנה"]

def words : List String := paragraph6 ++ paragraph7
abbrev fetusAcquires (shmuel : Bool) := shmuel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 1 = ["יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["שמואל"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 4 = ["המזכה", "לעובר", "לא", "קנה"]) ∧
    (fetusAcquires v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 3 = ["המזכה", "לעובר", "קנה"] ∧
     (words.drop 37).take 5 = ["והלכתא", "המזכה", "לעובר", "לא", "קנה"]) ∧
    (fetusAcquires a ≠ fetusAcquires b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TransferToFetus
