import VerifiedTalmud.Catalog
/-! 31a:10–11, 31a:18. Ravina extends the beam enactment to this material regardless of scarcity. Compare restoration in kind with payment of value, numbering festival days from one. In the response to Rabbi Yehuda, an emergency allowance would explain the observed practice even under a restrictive ordinary rule. Compare predictions with the ordinary rule left open. -/
namespace Talmud.TheBeamAndAnEmergencyPrecedent
open Catalog

def paragraph10 : List String := ["פשיטא", "מאי", "שנא", "מעצים", "מהו", "דתימא", "עצים", "שכיחי", "אבל", "האי", "לא", "שכיחא", "אימא", "לא", "קמ\"ל"]
def paragraph11 : List String := ["הני", "מילי", "בגו", "שבעה", "אבל", "לבתר", "שבעה", "הדר", "בעיניה", "ואי", "חברו", "בטינא", "ואפילו", "לאחר", "שבעה", "נמי", "יהיב", "ליה", "דמי"]
def paragraph18 : List String := ["וא\"ר", "יהודה", "מעשה"]
def context31ap9 : List String := ["אמר", "רבינא", "האי", "כשורא", "דמטללתא", "דגזולה", "עבדי", "ליה", "רבנן", "תקנתא", "משום", "תקנת", "מריש"]
def context31bp1 : List String := ["בבני", "כרכין", "שהיו", "מורישין", "את", "לולביהן", "לבני", "בניהן", "אמרו", "(להם)", "משם", "ראיה", "אין", "שעת", "הדחק", "ראיה"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph18

def payValue (day : Nat) (mortared : Bool) := decide (day ≤ 7) || mortared

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context31ap9.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 2 = ["וא\"ר", "יהודה"]) else
  false

theorem lastingAttachment (d : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 6).take 6 = ["עצים", "שכיחי", "אבל", "האי", "לא", "שכיחא"] ∧
     (words.drop 24).take 10 = ["ואי", "חברו", "בטינא", "ואפילו", "לאחר", "שבעה", "נמי", "יהיב", "ליה", "דמי"]) ∧
    (payValue d true ≠ payValue d false ↔ 7 < d) := by
  refine ⟨by decide, ?_⟩
  simp [payValue] <;> omega

theorem limitedPrecedent (general emergency : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context31bp1.drop 2).take 6 = ["שהיו", "מורישין", "את", "לולביהן", "לבני", "בניהן"] ∧
     (context31bp1.drop 12).take 4 = ["אין", "שעת", "הדחק", "ראיה"] ∧
     (words.drop 34).take 3 = ["וא\"ר", "יהודה", "מעשה"]) ∧
    ((general || emergency) ≠ true ↔ general = false ∧ emergency = false) := by
  refine ⟨by decide, ?_⟩
  cases general <;> cases emergency <;> decide

end Talmud.TheBeamAndAnEmergencyPrecedent
