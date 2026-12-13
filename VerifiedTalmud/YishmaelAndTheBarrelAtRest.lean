import VerifiedTalmud.Catalog
/-! 40b:15–16. In the two cases of the Mishnah, designating a place changes the answer only when the custodian moved the barrel for personal use and has already put it down. The following question about Yishmael concerns the first case. Holding location and timing fixed, personal use changes liability precisely when a place had been fixed or the barrel is still in hand. The model records the Mishnah’s outcomes without settling the later attribution. -/
namespace Talmud.YishmaelAndTheBarrelAtRest
open Catalog

def paragraph15 : List String := ["מתני׳", "המפקיד", "חבית", "אצל", "חבירו", "ולא", "יחדו", "לה", "בעלים", "מקום", "וטלטלה", "ונשתברה", "אם", "מתוך", "ידו", "נשברה", "לצורכו", "חייב", "לצורכה", "פטור", "אם", "משהניחה", "נשברה", "בין", "לצורכו", "בין", "לצורכה", "פטור", "יחדו", "לה", "הבעלים", "מקום", "וטלטלה", "ונשברה", "בין", "מתוך", "ידו", "ובין", "משהניחה", "לצורכו", "חייב", "לצורכה", "פטור:"]
def paragraph16 : List String := ["גמ׳", "הא", "מני", "רבי", "ישמעאל", "היא", "דאמר", "לא", "בעינן", "דעת", "בעלים", "דתניא", "הגונב", "טלה", "מן", "העדר", "וסלע", "מן", "הכיס", "למקום", "שגנב", "יחזיר", "דברי", "רבי", "ישמעאל", "רבי", "עקיבא", "אומר"]

def words : List String := paragraph15 ++ paragraph16
def liable (assigned own stillHeld : Bool) := own && (assigned || stillHeld)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 46).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 68).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (o h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 5 = ["ולא", "יחדו", "לה", "בעלים", "מקום"] ∧
     (words.drop 20).take 3 = ["אם", "משהניחה", "נשברה"] ∧
     (words.drop 28).take 4 = ["יחדו", "לה", "הבעלים", "מקום"]) ∧
    (liable true o h ≠ liable false o h ↔ o = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases h <;> decide

theorem consequence (a h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 4 = ["לצורכו", "חייב", "לצורכה", "פטור"] ∧
     (words.drop 34).take 5 = ["בין", "מתוך", "ידו", "ובין", "משהניחה"] ∧
     (words.drop 50).take 4 = ["לא", "בעינן", "דעת", "בעלים"]) ∧
    (liable a true h ≠ liable a false h ↔ a = true ∨ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

end Talmud.YishmaelAndTheBarrelAtRest
