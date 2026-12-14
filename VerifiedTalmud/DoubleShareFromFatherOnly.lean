import VerifiedTalmud.Catalog
/-! 111b:1–3. “In all that is found to him”: to him, the father, not to her; the flags mark a firstborn and the father’s estate. “The first of his strength”: his, not hers; the mother’s estate gives no double share. -/
namespace Talmud.DoubleShareFromFatherOnly
open Catalog

def paragraph1 : List String := ["אמר", "ליה", "לשמעיה", "גוד", "לית", "דין", "צבי", "למילף", "וטעמא", "מאי", "אמר", "אביי", "אמר", "קרא", "(דברים", "כא,", "יז)", "בכל", "אשר", "ימצא", "לו", "לו", "ולא", "לה"]
def paragraph2 : List String := ["ואימא", "הני", "מילי", "בחור", "שנשא", "אלמנה", "אבל", "בחור", "שנשא", "בתולה", "ה\"נ", "דשקיל"]
def paragraph3 : List String := ["א\"ר", "נחמן", "בר", "יצחק", "אמר", "קרא", "(דברים", "כא,", "יז)", "ראשית", "אונו", "אונו", "ולא", "אונה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev doubleShare (firstborn fromFather : Bool) : Bool := firstborn && fromFather

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 2 = ["אמר", "אביי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 37).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 17).take 7 = ["בכל", "אשר", "ימצא", "לו", "לו", "ולא", "לה"]) ∧
    (doubleShare true false = false ∧ doubleShare true true = true ∧ doubleShare false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 47).take 3 = ["אונו", "ולא", "אונה"]) ∧
    (doubleShare f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DoubleShareFromFatherOnly
