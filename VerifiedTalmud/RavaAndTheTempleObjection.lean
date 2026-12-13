import VerifiedTalmud.Catalog
/-! 29b:7–9. Compare a rule keyed to Shabbat alone with a candidate that also makes an exception for the Temple. Rava’s question isolates their only point of disagreement. When the act falls outside the category of labor, conditioning a ban solely on labor cannot reproduce the first day-based distinction on Shabbat. -/
namespace Talmud.RavaAndTheTempleObjection
open Catalog

def paragraph7 : List String := ["גמ׳", "מנה\"מ", "אמר", "רבי", "לוי", "בר", "לחמא", "אמר", "רבי", "חמא", "בר", "חנינא", "כתוב", "אחד", "אומר", "(ויקרא", "כג,", "כד)", "שבתון", "זכרון", "תרועה", "וכתוב", "אחד", "אומר", "(במדבר", "כט,", "א)", "יום", "תרועה", "יהיה", "לכם", "לא", "קשיא", "כאן", "ביו\"ט", "שחל", "להיות", "בשבת", "כאן", "ביום", "טוב", "שחל", "להיות", "בחול"]
def paragraph8 : List String := ["אמר", "רבא", "אי", "מדאורייתא", "היא", "במקדש", "היכי", "תקעינן", "ועוד", "הא", "לאו", "מלאכה", "היא", "דאצטריך", "קרא", "למעוטי"]
def paragraph9 : List String := ["דתנא", "דבי", "שמואל", "(במדבר", "כט,", "א)", "כל", "מלאכת", "עבודה", "לא", "תעשו", "יצתה", "תקיעת", "שופר", "ורדיית", "הפת", "שהיא", "חכמה", "ואינה", "מלאכה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def blanket (sabbath : Bool) := !sabbath
def localRule (sabbath temple : Bool) := !sabbath || temple

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 9).take 3 = ["חמא", "בר", "חנינא"]) else
  if p = «rava» then decide ((words.drop 45).take 1 = ["רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 61).take 2 = ["דבי", "שמואל"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 2 = ["זכרון", "תרועה"] ∧
     (words.drop 27).take 4 = ["יום", "תרועה", "יהיה", "לכם"] ∧
     (words.drop 49).take 3 = ["במקדש", "היכי", "תקעינן"]) ∧
    (blanket s ≠ localRule s t ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (s labor : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 52).take 5 = ["ועוד", "הא", "לאו", "מלאכה", "היא"] ∧
     (words.drop 71).take 5 = ["יצתה", "תקיעת", "שופר", "ורדיית", "הפת"] ∧
     (words.drop 76).take 4 = ["שהיא", "חכמה", "ואינה", "מלאכה"]) ∧
    ((s && labor) = s ↔ s = false ∨ labor = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases labor <;> decide

end Talmud.RavaAndTheTempleObjection
