import VerifiedTalmud.Catalog
/-! 11b:2–4. Reason 1 is that Solomon had a further distinction, ruling over the higher and lower realms; reason 2 is that Sennacherib did not conquer Jerusalem; reason 3 is the provinces Darius lacked. The full count of 127 is that of Ahasuerus, supplied from the book of Esther; the verse of Daniel gives Darius 120. -/
namespace Talmud.KingsLeftOffTheList
open Catalog

def paragraph2 : List String := ["הניחא", "למ\"ד", "מלך", "והדיוט", "אלא", "למ\"ד", "מלך", "והדיוט", "ומלך", "מאי", "איכא", "למימר", "שלמה", "מילתא", "אחריתי", "הוה", "ביה", "שמלך", "על", "העליונים", "ועל", "התחתונים", "שנאמר", "(דברי", "הימים", "א", "כט,", "כג)", "וישב", "שלמה", "על", "כסא", "ה'"]
def paragraph3 : List String := ["והא", "הוה", "סנחריב", "דכתיב", "(ישעיהו", "לו,", "כ)", "מי", "בכל", "אלהי", "הארצות", "האלה", "אשר", "הצילו", "את", "ארצם", "מידי", "הא", "איכא", "ירושלים", "דלא", "כבשה"]
def paragraph4 : List String := ["והא", "איכא", "דריוש", "דכתיב", "(דניאל", "ו,", "כו)", "דריוש", "מלכא", "כתב", "לכל", "עממיא", "אומיא", "ולישניא", "די", "דיירין", "בכל", "ארעא", "שלמכון", "יסגא", "הא", "איכא", "שבע", "דלא", "מלך", "עלייהו", "דכתיב", "(דניאל", "ו,", "ב)", "שפר", "קדם", "דריוש", "והקים", "על", "מלכותא", "לאחשדרפניא", "מאה", "ועשרין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev excludedFor (p : Person) : Nat := if p = «king-solomon» then 1 else if p = «sennacherib» then 2 else if p = «darius» then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 12).take 2 = ["שלמה", "מילתא"]) else
  if p = «sennacherib» then decide ((words.drop 35).take 1 = ["סנחריב"]) else
  if p = «darius» then decide ((words.drop 57).take 1 = ["דריוש"]) else
  false

theorem textualCase  :
    (inPassage «king-solomon» = true ∧
     inPassage «sennacherib» = true ∧
     inPassage «darius» = true ∧
     (words.drop 17).take 5 = ["שמלך", "על", "העליונים", "ועל", "התחתונים"] ∧
     (words.drop 50).take 5 = ["הא", "איכא", "ירושלים", "דלא", "כבשה"]) ∧
    (excludedFor «king-solomon» = 1 ∧ excludedFor «sennacherib» = 2 ∧ excludedFor «darius» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (total held : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «sennacherib» = true ∧
     inPassage «darius» = true ∧
     (words.drop 75).take 6 = ["הא", "איכא", "שבע", "דלא", "מלך", "עלייהו"] ∧
     (words.drop 91).take 3 = ["לאחשדרפניא", "מאה", "ועשרין"]) ∧
    (total = 127 → held = 120 → total - held = 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KingsLeftOffTheList
