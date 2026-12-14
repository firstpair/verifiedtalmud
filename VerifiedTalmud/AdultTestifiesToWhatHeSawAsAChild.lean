import VerifiedTalmud.Catalog
/-! 28a:8–11. The first flag marks testimony about what he saw as a minor, the second another adult witness joining him. He may identify his father’s, his teacher’s or his brother’s handwriting. Only when an adult testifies with him. What he saw as an adult needs no such support. -/
namespace Talmud.AdultTestifiesToWhatHeSawAsAChild
open Catalog

def paragraph8 : List String := ["מתני׳", "ואלו", "נאמנין", "להעיד", "בגודלן", "מה", "שראו", "בקוטנן", "נאמן", "אדם", "לומר", "זה", "כתב", "ידו", "של", "אבא", "וזה", "כתב", "ידו", "של", "רבי", "וזה", "כתב", "ידו", "של", "אחי"]
def paragraph9 : List String := ["זכור", "הייתי", "בפלונית", "שיצאה", "בהינומא", "וראשה", "פרוע", "ושהיה", "איש", "פלוני", "יוצא", "מבית", "הספר", "לטבול", "לאכול", "בתרומה", "ושהיה", "חולק", "עמנו", "על", "הגורן", "והמקום", "הזה", "בית", "הפרס", "ועד", "כאן", "היינו", "באין", "בשבת"]
def paragraph10 : List String := ["אבל", "אין", "אדם", "נאמן", "לומר", "דרך", "היה", "לפלוני", "במקום", "הזה", "מעמד", "ומספד", "היה", "לפלוני", "במקום", "הזה:"]
def paragraph11 : List String := ["גמ׳", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "והוא", "שיש", "גדול", "עמו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev believed (sawAsMinor adultJoins : Bool) := !sawAsMinor || adultJoins

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 74).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 8).take 8 = ["נאמן", "אדם", "לומר", "זה", "כתב", "ידו", "של", "אבא"]) ∧
    (believed s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 79).take 4 = ["והוא", "שיש", "גדול", "עמו"]) ∧
    (believed true false = false ∧ believed false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AdultTestifiesToWhatHeSawAsAChild
