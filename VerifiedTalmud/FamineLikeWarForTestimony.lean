import VerifiedTalmud.Catalog
/-! 114b:14–15. She reports what she imagines; so in wartime she is believed only when she says he died in his bed. Flags: wartime, and a report of death in bed. He first thought famine unlike war, so she would be believed; after the woman who left her husband in a famine he ruled famine like war, so she is believed only with a report like death in bed. The first flag marks the retraction. -/
namespace Talmud.FamineLikeWarForTestimony
open Catalog

def paragraph14 : List String := ["אמר", "רבא", "מאי", "טעמא", "דמלחמה", "משום", "דאמרה", "בדדמי", "סלקא", "דעתא", "בכל", "הני", "דאיקטול", "הוא", "פליט", "אם", "תימצא", "לומר", "כיון", "דשלום", "בינו", "לבינה", "נטרא", "עד", "דחזיא", "זימנין", "דמחו", "ליה", "בגירא", "או", "ברומחא", "וסברא", "ודאי", "מת", "ואיכא", "דעבד", "סמתרי", "וחיה"]
def paragraph15 : List String := ["סבר", "רבא", "למימר", "רעבון", "אינו", "כמלחמה", "דלא", "אמרה", "בדדמי", "הדר", "אמר", "רבא", "רעבון", "הרי", "הוא", "כמלחמה", "דההיא", "דאתת", "לקמיה", "דרבא", "אמרה", "ליה", "בעלי", "מת", "ברעב", "אמר", "לה", "שפיר", "עבדת", "דשיזבת", "נפשיך", "ס\"ד", "דבההוא", "פורתא", "דנפפיתא", "דשבקת", "ליה", "הוה", "חיי", "אמרה", "ליה", "מר", "נמי", "ידע", "דכי", "האי", "גוונא", "לא", "חיי"]

def words : List String := paragraph14 ++ paragraph15
abbrev warCredible (war diedInBed : Bool) := !war || diedInBed
abbrev famineCredible (retracted diedInBed : Bool) := !retracted || diedInBed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבא", "מאי", "טעמא", "דמלחמה", "משום", "דאמרה", "בדדמי"]) ∧
    (warCredible true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 47).take 7 = ["הדר", "אמר", "רבא", "רעבון", "הרי", "הוא", "כמלחמה"]) ∧
    (famineCredible true b = b ∧ famineCredible false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FamineLikeWarForTestimony
