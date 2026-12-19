import VerifiedTalmud.Catalog
/-! 42b:1–3. Trace Rabbi Yirmeya’s question from Rabbi Zeira to Rabbi Avin. The bird analogy addresses the inner location. For this discussion a later external encounter is an independent source and the earlier immersion cannot cover it. Both stated kinds of bleeding already have entries. Use the answer immediately following the question, a dry birth with the emergence criterion in Rav Hoshaya’s explanation. The flags separate textual categories. -/
namespace Talmud.ImmersionAndTheDryBirthCase
open Catalog

def paragraph1 : List String := ["התם", "אין", "לה", "טומאה", "בחוץ", "הכא", "כי", "נפיק", "לבראי", "ליטמי", "הכא", "נמי", "כשיצא", "לחוץ"]
def paragraph2 : List String := ["אי", "יצא", "לחוץ", "מאי", "למימרא", "מהו", "דתימא", "מגו", "דמהני", "טבילה", "לדם", "דאיכא", "גואי", "תהני", "נמי", "להאי", "קמ\"ל"]
def paragraph3 : List String := ["שמעתין", "איפריק", "אלא", "יולדת", "אי", "בימי", "נדה", "נדה", "אי", "בימי", "זיבה", "זיבה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context42ap19 : List String := ["א\"ל", "רבי", "ירמיה", "לר'", "זירא", "בירידה", "אמאי", "טמאה", "טומאה", "בלועה", "היא", "א\"ל", "זיל", "שייליה", "לרבי", "אבין", "דאסברית", "ניהליה", "וכרכיש", "לי", "ברישיה", "בי", "מדרשא"]
def context42ap20 : List String := ["אזל", "שייליה", "א\"ל", "עשאוה", "כנבלת", "עוף", "טהור", "שמטמאה", "בגדים", "בבית", "הבליעה", "מי", "דמי"]
def context42bp5 : List String := ["כגון", "שהוציא", "ולד", "ראשו", "חוץ", "לפרוזדור", "וכדרב", "אושעיא", "דאמר", "רב", "אושעיא", "גזרה", "שמא", "יוציא", "הולד", "ראשו", "חוץ", "לפרוזדור"]
def context42bp4 : List String := ["הכא", "במאי", "עסקינן", "בלידה", "יבשתא", "לידה", "יבשתא", "מאי", "מטמא", "בפנים", "כבחוץ", "איכא"]
def exposed (inside immersed : Bool) := !inside || !immersed
def distinctCase (ordinary unusual headBeyond : Bool) :=
  !(ordinary || unusual) && headBeyond
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context42ap19.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((context42ap19.drop 3).take 2 = ["לר'", "זירא"]) else
  if p = «rabbi-avin-(ravin)» then decide ((context42ap19.drop 14).take 2 = ["לרבי", "אבין"]) else
  if p = «rav-hoshaya» then decide ((context42bp5.drop 9).take 2 = ["רב", "אושעיא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 0).take 5 = ["התם", "אין", "לה", "טומאה", "בחוץ"] ∧
     (words.drop 21).take 6 = ["מגו", "דמהני", "טבילה", "לדם", "דאיכא", "גואי"] ∧
     (words.drop 30).take 1 = ["קמ\"ל"]) ∧
    (((context42ap20.drop 3).take 4 = ["עשאוה", "כנבלת", "עוף", "טהור"]) ∧ (exposed i true = true ↔ i = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b h : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 35).take 8 = ["אי", "בימי", "נדה", "נדה", "אי", "בימי", "זיבה", "זיבה"]) ∧
    (((context42bp4.drop 3).take 2 = ["בלידה", "יבשתא"]) ∧ (distinctCase a b h = true ↔ a = false ∧ b = false ∧ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases h <;> decide

end Talmud.ImmersionAndTheDryBirthCase
