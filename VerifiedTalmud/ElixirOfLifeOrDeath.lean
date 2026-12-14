import VerifiedTalmud.Catalog
/-! 88b:4. A true flag marks those who approach it with the right hand and a false flag those who approach with the left. Two crowns are tied to each utterance. -/
namespace Talmud.ElixirOfLifeOrDeath
open Catalog

def words : List String := ["היינו", "דאמר", "רבא", "למיימינין", "בה", "סמא", "דחיי", "למשמאילים", "בה", "סמא", "דמותא", "ד\"א", "נגידים", "כל", "דיבור", "ודיבור", "שיצא", "מפי", "הקב\"ה", "קושרים", "לו", "שני", "כתרים:", "א\"ר", "יהושע", "בן", "לוי", "מ\"ד", "(שיר", "השירים", "א,", "יג)", "צרור", "המור", "דודי", "לי", "בין", "שדי", "ילין", "אמרה", "כנסת", "ישראל", "לפני", "הקב\"ה", "רבש\"ע", "אף", "על", "פי", "שמיצר", "ומימר", "לי", "דודי", "בין", "שדי", "ילין", "(שיר", "השירים", "א,", "יד)", "אשכול", "הכופר", "דודי", "לי", "בכרמי", "עין", "גדי", "מי", "שהכל", "שלו", "מכפר", "לי", "על", "עון", "גדי", "שכרמתי", "לי", "מאי", "משמע", "דהאי", "כרמי", "לישנא", "דמכניש", "הוא", "אמר", "מר", "זוטרא", "בריה", "דרב", "נחמן", "כדתנן", "כסא", "של", "כובס", "שכורמים", "עליו", "את", "הכלים:"]

abbrev life (rightHanded : Bool) := rightHanded

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 24).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 3).take 8 = ["למיימינין", "בה", "סמא", "דחיי", "למשמאילים", "בה", "סמא", "דמותא"]) ∧
    (life r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 19).take 4 = ["קושרים", "לו", "שני", "כתרים:"]) ∧
    (c = 2*n → n = 1 → c = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ElixirOfLifeOrDeath
