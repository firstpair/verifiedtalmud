import VerifiedTalmud.Catalog
/-! 11b:1, 11b:2. Rav Aḥa bar Yaakov starts with two goats required to qualify for the lottery. Under a strict majority of fit animals the possibility of a defective one remains compatible with the presumption. Require fitness for the altar before assignment and assume that inspection requires an intact animal. Only the conjunction of relevance and unavailable inspection presents this argument’s problem. -/
namespace Talmud.MajorityAndTheScapegoat
open Catalog

def paragraph1 : List String := ["דילמא", "חד", "מינייהו", "טריפה", "הוא", "אלא", "לאו", "משום", "דאמרינן", "זיל", "בתר", "רובא"]
def paragraph2 : List String := ["וכי", "תימא", "מאי", "נפקא", "לן", "מינה", "הא", "אין", "גורל", "קובע", "לעזאזל", "אלא", "בדבר", "הראוי", "לשם", "וכי", "תימא", "דבדקינן", "ליה", "והתנן", "לא", "היה", "מגיע", "למחצית", "ההר", "עד", "שנעשה", "אברים", "אברים"]

def words : List String := paragraph1 ++ paragraph2
def context11ap17 : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "אתיא", "משעיר", "המשתלח", "דרחמנא", "אמר", "(ויקרא", "טז,", "ז)", "ולקח", "את", "שני", "השעירים", "שיהו", "שניהם", "שוים", "וליחוש"]
def presumed (fit unfit : Nat) := decide (unfit < fit)
def evidence (requiresFit intact : Bool) := requiresFit && !intact
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((context11ap17.drop 0).take 5 = ["רב", "אחא", "בר", "יעקב", "אמר"]) else
  false

theorem majority (k : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["דילמא", "חד", "מינייהו", "טריפה", "הוא"]) ∧
    (((context11ap17.drop 17).take 3 = ["שיהו", "שניהם", "שוים"]) ∧ (0 < k → presumed (k+1) k = true ∧ k ≠ 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [presumed]
  omega

theorem postCheck (req intact : Bool) :
    ((words.drop 19).take 8 = ["אין", "גורל", "קובע", "לעזאזל", "אלא", "בדבר", "הראוי", "לשם"] ∧
     (words.drop 37).take 4 = ["עד", "שנעשה", "אברים", "אברים"]) ∧
    (evidence req intact = true ↔ req = true ∧ intact = false) := by
  refine ⟨by decide, ?_⟩
  cases req <;> cases intact <;> decide

end Talmud.MajorityAndTheScapegoat
