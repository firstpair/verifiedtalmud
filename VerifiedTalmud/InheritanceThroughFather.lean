import VerifiedTalmud.Catalog
/-! 109a:1–2, 109a:3–4, 109a:5–7, 109a:9. The comparison in redemption of an ancestral field itself depends on the levirate argument. Counting independent grounds removes the numerical advantage. Use only the property that blocks levirate marriage to compare each child with the father. This does not equate the children’s individual inheritance ranks. In the reduced family tree their claim passes through him. Despite textual order a living father excludes them with or without surviving brothers of the deceased. Hold the father alive. Giving a daughter priority only over brothers would fail to account for transfer away from him as required by this derivation. -/
namespace Talmud.InheritanceThroughFather
open Catalog

def paragraph1 : List String := ["דהכא", "תרתי", "והכא", "חדא"]
def paragraph2 : List String := ["שדה", "אחוזה", "גופה", "מהאי", "טעמא", "הוא", "דקא", "קיימא", "ליה", "לתנא", "כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן", "הא", "יש", "בן", "אין", "יבום"]
def paragraph3 : List String := ["אימא", "שארו", "זה", "האב", "מלמד", "שהאב", "קודם", "לבת", "יכול", "יקדים", "לבן", "ת\"ל", "הקרוב", "קרוב", "קרוב", "קודם"]
def paragraph4 : List String := ["כיון", "דלענין", "יבום", "בן", "ובת", "כי", "הדדי", "נינהו", "לענין", "נחלה", "נמי", "בן", "ובת", "כי", "הדדי", "נינהו"]
def paragraph5 : List String := ["ואימא", "שארו", "זה", "האב", "מלמד", "שהאב", "קודם", "לאחי", "האב", "יכול", "יקדים", "לאחין", "תלמוד", "לומר", "הקרוב", "קרוב", "קרוב", "קודם"]
def paragraph6 : List String := ["אחי", "האב", "לא", "צריכי", "קרא", "אחי", "האב", "מכח", "מאן", "קא", "אתו", "מכח", "אב", "קאי", "אב", "קא", "ירתי", "אחי", "האב"]
def paragraph7 : List String := ["והא", "קראי", "לאו", "הכי", "כתיבי", "דכתיב", "(במדבר", "כז,", "יא)", "ואם", "אין", "אחים", "לאביו", "וגו'", "קראי", "שלא", "כסדרן", "כתיבי"]
def paragraph9 : List String := ["ואימא", "במקום", "בת", "אתה", "מעביר", "נחלה", "מן", "האחין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph9
def context108bp6 : List String := ["טעמא", "דאיכא", "האי", "פירכא", "הא", "לאו", "הכי", "הוה", "אמינא", "אח", "עדיף", "תיפוק", "ליה"]
def context109ap8 : List String := ["והאי", "תנא", "מייתי", "לה", "מהכא", "דתניא", "את", "זו", "דרש", "רבי", "ישמעאל", "ברבי", "יוסי", "(במדבר", "כז,", "ח)", "איש", "כי", "ימות", "ובן", "אין", "לו", "וגו'", "במקום", "בת", "אתה", "מעביר", "נחלה", "מן", "האב", "ואי", "אתה", "מעביר", "נחלה", "מן", "האב", "במקום", "אחין"]
def context109bp1 : List String := ["ואי", "אתה", "מעביר", "נחלה", "מן", "האב", "אפילו", "במקום", "בת", "אם", "כן", "לא", "נכתוב", "רחמנא", "והעברתם"]
def independentGrounds (fieldDepends : Bool) := if fieldDepends then 1 else 2
def blocks (son daughter : Bool) := son || daughter
def fatherTakes (child father : Bool) := !child && father
def uncleTakes (child father brother : Bool) := !child && !father && !brother
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((context109ap8.drop 9).take 4 = ["רבי", "ישמעאל", "ברבי", "יוסי"]) else
  false

theorem noDoubleCount  :
    ((words.drop 0).take 4 = ["דהכא", "תרתי", "והכא", "חדא"] ∧
     (words.drop 4).take 5 = ["שדה", "אחוזה", "גופה", "מהאי", "טעמא"]) ∧
    (((context108bp6.drop 7).take 4 = ["הוה", "אמינא", "אח", "עדיף"]) ∧ (independentGrounds true = 1 ∧ independentGrounds false = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem daughterFirst  :
    ((words.drop 34).take 3 = ["יכול", "יקדים", "לבן"] ∧
     (words.drop 43).take 7 = ["דלענין", "יבום", "בן", "ובת", "כי", "הדדי", "נינהו"]) ∧
    (blocks true false = blocks false true ∧ fatherTakes (blocks false true) true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem mediatedClaim (child brother : Bool) :
    ((words.drop 67).take 3 = ["יכול", "יקדים", "לאחין"] ∧
     (words.drop 87).take 8 = ["מכח", "אב", "קאי", "אב", "קא", "ירתי", "אחי", "האב"] ∧
     (words.drop 109).take 4 = ["קראי", "שלא", "כסדרן", "כתיבי"]) ∧
    (uncleTakes child true brother = false) := by
  refine ⟨by decide, ?_⟩
  cases child <;> cases brother <;> decide

theorem transfer  :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 113).take 8 = ["ואימא", "במקום", "בת", "אתה", "מעביר", "נחלה", "מן", "האחין"]) ∧
    (((context109bp1.drop 11).take 4 = ["לא", "נכתוב", "רחמנא", "והעברתם"]) ∧ (fatherTakes false true ≠ fatherTakes true true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InheritanceThroughFather
