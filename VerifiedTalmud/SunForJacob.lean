import VerifiedTalmud.Catalog
/-! 91b:5–7. The flag marks that the sun shone for the whole world. The second flag marks the early sunset. Rabbi Yitzḥak, who gives the explanation, is not identified. -/
namespace Talmud.SunForJacob
open Catalog

def paragraph5 : List String := ["אמר", "ר'", "עקיבא", "שאלתי", "את", "רבן", "גמליאל", "ואת", "רבי", "יהושע", "באיטליז", "של", "אימאום", "שהלכו", "ליקח", "בהמה", "למשתה", "בנו", "של", "רבן", "גמליאל", "כתיב", "ויזרח", "לו", "השמש", "וכי", "שמש", "לו", "לבד", "זרחה", "והלא", "לכל", "העולם", "זרחה"]
def paragraph6 : List String := ["אמר", "ר'", "יצחק", "שמש", "הבאה", "בעבורו", "זרחה", "בעבורו", "דכתיב", "(בראשית", "כח,", "י)", "ויצא", "יעקב", "מבאר", "שבע", "וילך", "חרנה", "וכתיב", "ויפגע", "במקום", "כי", "מטא", "לחרן", "אמר", "אפשר", "עברתי", "על", "מקום", "שהתפללו", "אבותי", "ואני", "לא", "התפללתי", "כד", "יהיב", "דעתיה", "למיהדר", "קפצה", "ליה", "ארעא", "מיד", "ויפגע", "במקום"]
def paragraph7 : List String := ["כד", "צלי", "בעי", "למיהדר", "אמר", "הקב\"ה", "צדיק", "זה", "בא", "לבית", "מלוני", "ויפטר", "בלא", "לינה", "מיד", "בא", "השמש"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev onlyForHim (shoneForAll : Bool) := !shoneForAll
abbrev departs (prayed sunSet : Bool) := prayed && !sunSet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["עקיבא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 5).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 8).take 2 = ["רבי", "יהושע"]) else
  if p = «jacob» then decide ((words.drop 47).take 1 = ["יעקב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 25).take 9 = ["וכי", "שמש", "לו", "לבד", "זרחה", "והלא", "לכל", "העולם", "זרחה"]) ∧
    (onlyForHim w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 92).take 3 = ["מיד", "בא", "השמש"]) ∧
    (departs true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SunForJacob
