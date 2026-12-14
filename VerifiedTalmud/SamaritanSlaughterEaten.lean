import VerifiedTalmud.Catalog
/-! 5b:9–10. Rabbi Asi testifies about Rabbi Yoḥanan, and the report adds Rabbi Asi himself. The reporter’s name is abbreviated. Had they not heard a correct ban, righteous men would have eaten forbidden food, which Heaven does not allow. So they heard it and did not accept it. -/
namespace Talmud.SamaritanSlaughterEaten
open Catalog

def paragraph9 : List String := ["קבלה", "מיניה", "או", "לא", "קבלה", "מיניה", "ת\"ש", "דאמר", "ר\"נ", "בר", "יצחק", "א\"ר", "אסי", "אני", "ראיתי", "את", "רבי", "יוחנן", "שאכל", "משחיטת", "כותי", "אף", "רבי", "אסי", "אכל", "משחיטת", "כותי", "ותהי", "בה", "רבי", "זירא", "לא", "שמיעא", "להו", "דאי", "הוה", "שמיעא", "להו", "הוו", "מקבלי", "לה", "או", "דלמא", "שמיע", "להו", "ולא", "קבלוה"]
def paragraph10 : List String := ["הדר", "פשיט", "לנפשיה", "מסתברא", "דשמיע", "להו", "ולא", "קבלוה", "דאי", "ס\"ד", "לא", "שמיע", "להו", "ואי", "הוה", "שמיע", "להו", "הוו", "מקבלי", "לה", "היכי", "מסתייעא", "מילתא", "למיכל", "איסורא", "השתא", "בהמתן", "של", "צדיקים", "אין", "הקב\"ה", "מביא", "תקלה", "על", "ידן", "צדיקים", "עצמן", "לא", "כל", "שכן"]

def words : List String := paragraph9 ++ paragraph10
abbrev ate (p : Person) : Bool := decide (p = «rabbi-yochanan-b-napacha») || decide (p = «rabbi-assi»)
abbrev mishap (heardBan banCorrect : Bool) := !heardBan && banCorrect

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 3 = ["את", "רבי", "יוחנן"]) else
  if p = «rabbi-assi» then decide ((words.drop 21).take 3 = ["אף", "רבי", "אסי"]) else
  if p = «rav-zera» then decide ((words.drop 29).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 13).take 14 = ["אני", "ראיתי", "את", "רבי", "יוחנן", "שאכל", "משחיטת", "כותי", "אף", "רבי", "אסי", "אכל", "משחיטת", "כותי"]) ∧
    (ate «rabbi-yochanan-b-napacha» = true ∧ ate «rabbi-assi» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 50).take 5 = ["מסתברא", "דשמיע", "להו", "ולא", "קבלוה"]) ∧
    (mishap h c = false ↔ h = true ∨ c = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.SamaritanSlaughterEaten
