import VerifiedTalmud.Catalog
/-! 23b:2–3. A true flag marks the corner where his wife prayed. The story reports that her corner came first. The flag says he was hired for the day. A day laborer does not interrupt his work. -/
namespace Talmud.AbbaHilkiyahClouds
open Catalog

def paragraph2 : List String := ["אמר", "לה", "לדביתהו", "ידענא", "דרבנן", "משום", "מיטרא", "קא", "אתו", "ניסק", "לאיגרא", "וניבעי", "רחמי", "אפשר", "דמרצי", "הקדוש", "ברוך", "הוא", "וייתי", "מיטרא", "ולא", "נחזיק", "טיבותא", "לנפשין", "סקו", "לאיגרא", "קם", "איהו", "בחדא", "זויתא", "ואיהי", "בחדא", "זויתא", "קדים", "סלוק", "ענני", "מהך", "זויתא", "דדביתהו", "כי", "נחית", "אמר", "להו", "אמאי", "אתו", "רבנן", "אמרו", "ליה", "שדרי", "לן", "רבנן", "לגבי", "דמר", "למיבעי", "רחמי", "אמיטרא", "אמר", "להו", "ברוך", "המקום", "שלא", "הצריך", "אתכם", "לאבא", "חלקיה"]
def paragraph3 : List String := ["אמרו", "ליה", "ידעינן", "דמיטרא", "מחמת", "מר", "הוא", "דאתא", "אלא", "לימא", "לן", "מר", "הני", "מילי", "דתמיהא", "לן", "מאי", "טעמא", "כי", "יהיבנא", "למר", "שלמא", "לא", "אסבר", "לן", "מר", "אפיה", "אמר", "להו", "שכיר", "יום", "הואי", "ואמינא", "לא", "איפגר", "ומאי", "טעמא", "דרא", "מר", "ציבי", "אחד", "כתפיה", "וגלימא", "אחד", "כתפיה", "אמר", "להו", "טלית", "שאולה", "היתה", "להכי", "שאלי", "ולהכי", "לא", "שאלי"]

def words : List String := paragraph2 ++ paragraph3
abbrev interrupts (hiredByDay : Bool) := !hiredByDay

def inPassage (p : Person) : Bool :=
  if p = «abba-hilkiyah» then decide ((words.drop 64).take 1 = ["חלקיה"]) else
  false

theorem textualCase (first wifeCorner : Bool) :
    (inPassage «abba-hilkiyah» = true ∧
     (words.drop 33).take 6 = ["קדים", "סלוק", "ענני", "מהך", "זויתא", "דדביתהו"]) ∧
    ((first = wifeCorner) → wifeCorner = true → first = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases wifeCorner <;> decide

theorem consequence (h : Bool) :
    (inPassage «abba-hilkiyah» = true ∧
     (words.drop 94).take 6 = ["שכיר", "יום", "הואי", "ואמינא", "לא", "איפגר"]) ∧
    (interrupts h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AbbaHilkiyahClouds
