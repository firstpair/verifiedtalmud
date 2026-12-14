import VerifiedTalmud.Catalog
/-! 84a:8–11. The record stores the two views: Rabbi Yoḥanan follows their present state and Reish Lakish their final state. The first flag marks a retraction, the second an earlier ruling that followed the present state. Rabbi Yoḥanan retracted in favor of Reish Lakish, so his final position follows the end. Rabbi Avin is left unnamed. -/
namespace Talmud.SinewsThatWillHarden
open Catalog

def paragraph8 : List String := ["איתמר", "גידין", "שסופן", "להקשות", "רבי", "יוחנן", "אמר", "נמנין", "עליהן", "בפסח", "ריש", "לקיש", "אמר", "אין", "נמנין", "עליהן", "בפסח", "ר'", "יוחנן", "אמר", "נמנין", "עליהן", "בתר", "השתא", "אזלינן", "ריש", "לקיש", "אמר", "אין", "נמנין", "עליהן", "בתר", "בסוף", "אזלינן"]
def paragraph9 : List String := ["איתיביה", "ריש", "לקיש", "לר'", "יוחנן", "כל", "הנאכל", "בשור", "הגדול", "יאכל", "בגדי", "הרך", "ומה", "הן", "ראשי", "כנפים", "והסחוסים", "הני", "אין", "אבל", "גידין", "שסופן", "להקשות", "לא", "א\"ל", "תנא", "הני", "וה\"ה", "להנך", "הני", "מ\"ט", "דהא", "מתאכלי", "בשור", "הגדול", "בשלקא", "הנך", "נמי", "מתאכלי", "בשור", "הגדול", "בשלקא"]
def paragraph10 : List String := ["א\"ל", "ר'", "ירמיה", "לרבי", "אבין", "כי", "אזלת", "לקמיה", "דר'", "אבהו", "רמי", "ליה", "מי", "אמר", "רבי", "יוחנן", "גידין", "שסופן", "להקשו'", "נמנין", "עליהן", "בפסח", "אלמא", "בתר", "השתא", "אזלינן", "והא", "בעא", "מיניה", "ריש", "לקיש", "מרבי", "יוחנן", "עור", "הראש", "של", "עגל", "הרך", "מהו", "שיטמא", "ואמר", "לו", "אין", "מטמא", "אלמא", "בתר", "בסוף", "אזלינן"]
def paragraph11 : List String := ["א\"ל", "דרמא", "לך", "הא", "לא", "חש", "לקמחיה", "הא", "הדר", "ביה", "רבי", "יוחנן", "לגבי", "דריש", "לקיש", "וא\"ל", "אל", "תקניטני", "שבלשון", "יחיד", "אני", "שונה", "אותה:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev registersFor (p : Person) : Option Bool := if p = «rabbi-yochanan-b-napacha» then some true else if p = «rabbi-shimon-b-lakish» then some false else none
abbrev followsEnd (retracted firstFollowedNow : Bool) := retracted || !firstFollowedNow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 4 = ["רבי", "יוחנן", "אמר", "נמנין"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 5 = ["ריש", "לקיש", "אמר", "אין", "נמנין"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 78).take 3 = ["ירמיה", "לרבי", "אבין"]) else
  if p = «rabbi-abahu» then decide ((words.drop 85).take 3 = ["אבהו", "רמי", "ליה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 1).take 3 = ["גידין", "שסופן", "להקשות"]) ∧
    (registersFor «rabbi-yochanan-b-napacha» = some true ∧ registersFor «rabbi-shimon-b-lakish» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 131).take 8 = ["הא", "הדר", "ביה", "רבי", "יוחנן", "לגבי", "דריש", "לקיש"]) ∧
    (followsEnd true n = true ∧ followsEnd false true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SinewsThatWillHarden
