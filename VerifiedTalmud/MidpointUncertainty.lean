import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MidpointUncertainty
open Catalog

/- SOURCE: Kiddushin 30a:13.
MODELING: Yosef’s verse objection. Classify by which side of the marker has more verses, leaving ties separate. Splitting an earlier verse into three adds two to the preceding count. -/

def firstHalf (p : Person) (beforeCount : Nat) (afterCount : Nat) := p=«rav-yosef-b-chiyya» ∧ beforeCount<afterCount

def attribution13 : List String := ["בעי", "רב", "יוסף", "והתגלח", "מהאי", "גיסא", "או", "מהאי", "גיסא", "א\"ל", "אביי", "פסוקי", "מיהא", "ליתו", "לימנוי'", "בפסוקי", "נמי", "לא", "בקיאינן", "דכי", "אתא", "רב", "אחא", "בר", "אדא", "אמר", "במערבא", "פסקי", "ליה", "להאי", "קרא", "לתלתא", "פסוקי", "(שמות", "יט,", "ט)", "ויאמר", "ה'", "אל", "משה", "הנה", "אנכי", "בא", "אליך", "בעב", "הענן"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution13.drop 10).take 1 = ["אביי"]) else
  if p = «rav-aha-b-adda» then decide ((attribution13.drop 21).take 4 = ["רב", "אחא", "בר", "אדא"]) else
  if p = «moses» then decide ((attribution13.drop 39).take 1 = ["משה"]) else
  false

theorem reversalWindow (beforeCount : Nat) (afterCount : Nat) : (participant «abaye» = true ∧
     participant «rav-aha-b-adda» = true ∧
     participant «moses» = true) ∧
    (firstHalf «rav-yosef-b-chiyya» beforeCount afterCount → (¬firstHalf «rav-yosef-b-chiyya» (beforeCount+2) afterCount ↔ afterCount-beforeCount≤2)) := by
  refine ⟨by decide, ?_⟩
  unfold firstHalf at *
  grind

theorem strictReversal (beforeCount : Nat) (afterCount : Nat) : (participant «abaye» = true ∧
     participant «rav-aha-b-adda» = true ∧
     participant «moses» = true) ∧
    (firstHalf «rav-yosef-b-chiyya» beforeCount afterCount ∧ afterCount<beforeCount+2 ↔ afterCount=beforeCount+1) := by
  refine ⟨by decide, ?_⟩
  unfold firstHalf at *
  grind

end Talmud.MidpointUncertainty
