import VerifiedTalmud.Catalog
/-! 102a:8–10. Rabbi Yose reports a conversation in Netzivin about Rabbi Yehuda ben Beteira, who has two namesakes and is not modeled. The elder cites the verse for a sandal; Rabbi Meir’s Mishnah validates a shoe once done. Rabbi Yaakov reports in his name that a soft shoe may be used from the outset. Rabbi Yaakov has namesakes and is not modeled. -/
namespace Talmud.ShoeOrSandalForHalitza
open Catalog

def paragraph8 : List String := ["ומנעל", "לכתחלה", "תנאי", "היא", "דתניא", "א\"ר", "יוסי", "פעם", "אחת", "הלכתי", "לנציבין", "מצאתי", "זקן", "אחד", "אמרתי", "לו", "כלום", "אתה", "בקי", "בר'", "יהודה", "בן", "בתירא", "אמר", "לי", "הן", "ועל", "שולחני", "הוא", "תדיר", "כלום", "ראית", "שחלץ", "ביבמה"]
def paragraph9 : List String := ["אמר", "לי", "ראיתי", "שחלץ", "הרבה", "פעמים", "במנעל", "או", "בסנדל", "אמר", "לי", "וכי", "חולצין", "במנעל", "והתורה", "אמרה", "נעלו", "ולא", "מנעלו", "אמרתי", "לו", "א\"כ", "מה", "ראה", "ר'", "מאיר", "לומר", "חלצה", "במנעל", "חליצתה", "כשירה"]
def paragraph10 : List String := ["רבי", "יעקב", "אומר", "משמו", "חולצין", "במנעל", "לכתחלה", "ומאן", "דאמר", "לכתחלה", "לא", "מאי", "טעמא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev shoeAccepted (abInitioView alreadyDone : Bool) := abInitioView || alreadyDone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 3 = ["יוסי", "פעם", "אחת"]) else
  if p = «rabbi-meir» then decide ((words.drop 59).take 2 = ["מאיר", "לומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 61).take 4 = ["חלצה", "במנעל", "חליצתה", "כשירה"]) ∧
    (shoeAccepted false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 69).take 3 = ["חולצין", "במנעל", "לכתחלה"]) ∧
    (shoeAccepted true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShoeOrSandalForHalitza
