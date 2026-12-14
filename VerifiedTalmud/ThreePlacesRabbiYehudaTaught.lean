import VerifiedTalmud.Catalog
/-! 117b:1–3. The numbers are an illustrative improvement and expense. He receives the lesser of the two, so the owner never profits at the dyer’s expense nor the reverse. The first flag selects Rabbi Yehuda’s view, the second that the deadline passed unpaid. Rabbi Yosei says he gives it; Rabbi Yehuda says he does not. -/
namespace Talmud.ThreePlacesRabbiYehudaTaught
open Catalog

def paragraph1 : List String := ["גמ׳", "אמר", "ר'", "יוחנן", "בשלשה", "מקומות", "שנה", "לנו", "רבי", "יהודה", "אסור", "לאדם", "שיהנה", "מממון", "חבירו", "חדא", "הא", "דתנן"]
def paragraph2 : List String := ["אידך", "מה", "היא", "דתנן", "הנותן", "צמר", "לצבע", "לצבוע", "לו", "אדום", "וצבעו", "שחור", "שחור", "וצבעו", "אדום", "ר'", "מאיר", "אומר", "נותן", "לו", "דמי", "צמרו", "רבי", "יהודה", "אומר", "אם", "השבח", "יותר", "על", "ההוצאה", "נותן", "לו", "היציאה", "ואם", "ההוצאה", "יתירה", "על", "השבח", "נותן", "לו", "את", "השבח"]
def paragraph3 : List String := ["ואידך", "מאי", "היא", "דתנן", "מי", "שפרע", "מקצת", "חובו", "והשליש", "את", "שטרו", "ואמר", "לו", "אם", "אין", "אני", "נותן", "לך", "מכאן", "ועד", "זמן", "פלוני", "תן", "לו", "שטרו", "הגיע", "זמן", "ולא", "נתן", "רבי", "יוסי", "אומר", "יתן", "רבי", "יהודה", "אומר", "לא", "יתן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev dyerGets (improvement expense : Nat) : Nat := if improvement > expense then expense else improvement
abbrev giveNote (yehudaView deadlinePassed : Bool) : Bool := !yehudaView && deadlinePassed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["יוחנן", "בשלשה", "מקומות"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 4 = ["שנה", "לנו", "רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 34).take 3 = ["מאיר", "אומר", "נותן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 89).take 4 = ["רבי", "יוסי", "אומר", "יתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 43).take 8 = ["אם", "השבח", "יותר", "על", "ההוצאה", "נותן", "לו", "היציאה"]) ∧
    (dyerGets 10 7 = 7 ∧ dyerGets 5 7 = 5 ∧ dyerGets 7 7 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 89).take 9 = ["רבי", "יוסי", "אומר", "יתן", "רבי", "יהודה", "אומר", "לא", "יתן"]) ∧
    (giveNote true d = false ∧ (giveNote y d = true ↔ y = false ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases d <;> decide

end Talmud.ThreePlacesRabbiYehudaTaught
