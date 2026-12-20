import VerifiedTalmud.Catalog
/-! 26b:18, 26b:23, 26b:30. Compare the three unpointed catchwords with the corresponding phrases in the cited paragraphs. Strip only the mnemonic marks and initial conjunction for this check. In the qualification attributed to Ravina or Rav Pappa compare releasing the woman with establishing a marriage. The suggested preference for a forbidden situation would extend the objection only to the latter. This tests the argument’s premise. Use the first statement and exposure as ordered dates. Compare Abaye’s exclusion starting with the false testimony and Rava’s exclusion from exposure onward, with inclusive lower bounds. -/
namespace Talmud.ThreeRulingsAndTheDateOfExclusion
open Catalog

def paragraph18 : List String := ["סימן", "דב\"ר", "ועריו\"ת", "גנ\"ב:"]
def paragraph23 : List String := ["פשיטא", "מהו", "דתימא", "הא", "עדיפא", "ליה", "דכתיב", "(משלי", "ט,", "יז)", "מים", "גנובים", "ימתקו", "וגו'", "קמ\"ל", "דכמה", "דקיימא", "הכי", "שכיחא", "ליה"]
def paragraph30 : List String := ["איתמר"]
def context26bp19 : List String := ["אמר", "רב", "נחמן", "אוכלי", "דבר", "אחר", "פסולין", "לעדות"]
def context26bp21 : List String := ["אמר", "רב", "נחמן", "החשוד", "על", "העריות", "כשר", "לעדות", "אמר", "רב", "ששת", "עני", "מרי", "ארבעין", "בכתפיה", "וכשר"]
def context26bp24 : List String := ["ואמר", "רב", "נחמן", "גנב", "ניסן", "וגנב", "תשרי", "לא", "שמיה", "גנב"]
def context26bp22 : List String := ["אמר", "רבא", "ומודה", "רב", "נחמן", "לענין", "עדות", "אשה", "שהוא", "פסול", "אמר", "רבינא", "ואיתימא", "רב", "פפא", "לא", "אמרן", "אלא", "לאפוקה", "אבל", "לעיולה", "לית", "לן", "בה"]
def context27ap1 : List String := ["עד", "זומם", "אביי", "אמר", "למפרע", "הוא", "נפסל", "ורבא", "אמר", "מיכן", "ולהבא", "הוא", "נפסל"]
def words : List String := paragraph18 ++ paragraph23 ++ paragraph30

def affected (release suspicious addMarriage : Bool) :=
  suspicious && (release || addMarriage)
def barred (fromDate atDate : Nat) := decide (fromDate ≤ atDate)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context26bp19.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «ravina-(i)» then decide ((context26bp22.drop 10).take 2 = ["אמר", "רבינא"]) else
  if p = «rav-pappa» then decide ((context26bp22.drop 12).take 3 = ["ואיתימא", "רב", "פפא"]) else
  if p = «abaye» then decide ((context27ap1.drop 2).take 3 = ["אביי", "אמר", "למפרע"]) else
  if p = «rava» then decide ((context27ap1.drop 7).take 6 = ["ורבא", "אמר", "מיכן", "ולהבא", "הוא", "נפסל"]) else
  false

theorem orderedHeads :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (context26bp19.drop 3).take 3 = ["אוכלי", "דבר", "אחר"] ∧
     (context26bp21.drop 3).take 3 = ["החשוד", "על", "העריות"] ∧
     (context26bp24.drop 3).take 4 = ["גנב", "ניסן", "וגנב", "תשרי"] ∧
     (words.drop 0).take 4 = ["סימן", "דב\"ר", "ועריו\"ת", "גנ\"ב:"]) ∧
    (["דבר","עריות","גנב"] = [["אוכלי","דבר","אחר"].getD 1 "", String.ofList ("העריות".toList.drop 1), ["גנב","ניסן"].getD 0 ""]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem direction (r s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-pappa» = true ∧
     (context26bp22.drop 15).take 9 = ["לא", "אמרן", "אלא", "לאפוקה", "אבל", "לעיולה", "לית", "לן", "בה"] ∧
     (words.drop 14).take 3 = ["מים", "גנובים", "ימתקו"] ∧
     (words.drop 19).take 5 = ["דכמה", "דקיימא", "הכי", "שכיחא", "ליה"]) ∧
    (affected r s true ≠ affected r s false ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem interveningEvidence (said exposed t : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 1 = ["איתמר"]) ∧
    (said ≤ exposed → (barred said t ≠ barred exposed t ↔ said ≤ t ∧ t < exposed)) := by
  refine ⟨by decide, ?_⟩
  simp [barred] <;> omega

end Talmud.ThreeRulingsAndTheDateOfExclusion
