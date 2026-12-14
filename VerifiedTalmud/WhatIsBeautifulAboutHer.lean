import VerifiedTalmud.Catalog
/-! 66b:5–6. Benefit was forbidden until she showed Rabbi Yishmael bar Rabbi Yosei something beautiful about her; the vow lifts when any examined feature proves beautiful. Each entry marks one feature found beautiful. Head, hair, eyes, ears, nose, lips, neck, belly and feet were found wanting; her name Likhlukhit was fitting, so the tenth feature succeeded and he permitted her. -/
namespace Talmud.WhatIsBeautifulAboutHer
open Catalog

def paragraph5 : List String := ["ההוא", "דאמר", "לה", "לדביתהו", "קונם", "שאי", "את", "נהנית", "לי", "עד", "שתראי", "מום", "יפה", "שביך", "לר'", "ישמעאל", "בר'", "יוסי"]
def paragraph6 : List String := ["אמר", "להם", "שמא", "ראשה", "נאה", "אמרו", "לו", "סגלגל", "שמא", "שערה", "נאה", "דומה", "לאניצי", "פשתן", "שמא", "עיניה", "נאות", "טרוטות", "הן", "שמא", "אזניה", "נאות", "כפולות", "הן", "שמא", "חוטמה", "נאה", "בלום", "הוא", "שמא", "שפתותיה", "נאות", "עבות", "הן", "שמא", "צוארה", "נאה", "שקוט", "הוא", "שמא", "כריסה", "נאה", "צבה", "הוא", "שמא", "רגליה", "נאות", "רחבות", "כשל", "אווזא", "שמא", "שמה", "נאה", "לכלוכית", "שמה", "אמר", "להן", "יפה", "קורין", "אותה", "לכלוכית", "שהיא", "מלוכלכת", "במומין", "ושרייה"]

def words : List String := paragraph5 ++ paragraph6
abbrev vowLifted (features : List Bool) : Bool := features.any id
abbrev examined : List Bool := [false, false, false, false, false, false, false, false, false, true]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 15).take 3 = ["ישמעאל", "בר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 9).take 5 = ["עד", "שתראי", "מום", "יפה", "שביך"]) ∧
    (vowLifted [false, false] = false ∧ vowLifted [false, true] = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 75).take 4 = ["יפה", "קורין", "אותה", "לכלוכית"]) ∧
    (examined.length = 10 ∧ vowLifted examined = true ∧ vowLifted (examined.take 9) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatIsBeautifulAboutHer
