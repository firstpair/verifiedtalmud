import VerifiedTalmud.Catalog
/-! 31a:9–10. The flags mark witnesses that the first (ancestral) claimant profited, and that the second did. Rav Naḥman sets profit against profit, so the land stays with the one whose ancestors held it. The flags are as before. Rava objects that when both claim to have profited the testimonies contradict each other, so the first’s testimony is discredited. -/
namespace Talmud.ProfitTestimoniesCancel
open Catalog

def paragraph9 : List String := ["זה", "אומר", "של", "אבותי", "וזה", "אומר", "של", "אבותי", "האי", "אייתי", "סהדי", "דאבהתיה", "ואכלה", "שני", "חזקה", "והאי", "אייתי", "סהדי", "דאכלה", "שני", "חזקה"]
def paragraph10 : List String := ["אמר", "רב", "נחמן", "אוקי", "אכילה", "לבהדי", "אכילה", "ואוקי", "ארעא", "בחזקת", "אבהתא", "א\"ל", "רבא", "הא", "עדות", "מוכחשת", "היא", "אמר", "ליה", "נהי", "דאיתכחש", "באכילתה"]

def words : List String := paragraph9 ++ paragraph10
abbrev ancestralClaimWins (firstProfited secondProfited : Bool) : Bool := firstProfited || !secondProfited
abbrev contradicted (firstProfited secondProfited : Bool) : Bool := firstProfited && secondProfited

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 21).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 33).take 3 = ["רבא", "הא", "עדות"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 8 = ["אוקי", "אכילה", "לבהדי", "אכילה", "ואוקי", "ארעא", "בחזקת", "אבהתא"]) ∧
    (ancestralClaimWins true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 4 = ["הא", "עדות", "מוכחשת", "היא"]) ∧
    (contradicted f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ProfitTestimoniesCancel
