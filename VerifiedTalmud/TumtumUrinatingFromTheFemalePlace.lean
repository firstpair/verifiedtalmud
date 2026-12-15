import VerifiedTalmud.Catalog
/-! 42b:1–2. Everyone agrees he is not a distinct entity; the doubt is whether he is male or female. The first flag is that he is a distinct entity; the second that his sex is in doubt. He ruled it non-sacred, not fearing that the male organ turned inward. The first flag is that it urinates from the male place; the second that one is concerned about a change. Plain Rabbi Elazar giving a ruling is taken to be the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.TumtumUrinatingFromTheFemalePlace
open Catalog

def paragraph1 : List String := ["בן", "יהודה", "למימר", "טומטום", "בריה", "הוא", "ולא", "קדוש", "לא", "דכולי", "עלמא", "טומטום", "בבריה", "לא", "מספקא", "זכר", "ונקבה", "הוא", "דמספקא"]
def paragraph2 : List String := ["מטיל", "מים", "במקום", "זכרות", "דכולי", "עלמא", "לא", "פליגי", "דזכר", "הוא", "כי", "פליגי", "במטיל", "מים", "במקום", "נקבות", "מר", "סבר", "חיישינן", "שמא", "נהפכה", "זכרותו", "לנקבותו", "ומר", "סבר", "לא", "חיישינן", "כי", "הא", "דהורה", "רבי", "אלעזר", "בבהמה", "מטיל", "מים", "במקום", "נקבות", "חולין"]

def words : List String := paragraph1 ++ paragraph2
abbrev doubtful (distinctEntity sexDoubt : Bool) : Bool := !distinctEntity && sexDoubt
abbrev sacredFirstborn (urinatesMale concernChanged : Bool) : Bool := urinatesMale || concernChanged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 49).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 4 = ["זכר", "ונקבה", "הוא", "דמספקא"]) ∧
    (doubtful false true = true ∧ doubtful true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 52).take 5 = ["מטיל", "מים", "במקום", "נקבות", "חולין"]) ∧
    (sacredFirstborn false false = false ∧ sacredFirstborn true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TumtumUrinatingFromTheFemalePlace
