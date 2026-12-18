import VerifiedTalmud.Catalog
/-! 103b:1–3. The flags say whether he speaks good and whether he speaks bad. Rabbi Yohanan: the filth from the serpent ceased for those who stood at Sinai. -/
namespace Talmud.TheRighteousAndTheSerpent
open Catalog

def paragraph1 : List String := ["רעה", "היא", "אצל", "צדיקים", "שנא'", "(בראשית", "לא,", "כד)", "השמר", "לך", "פן", "תדבר", "עם", "יעקב", "מטוב", "עד", "רע", "בשלמא", "רע", "לחיי", "אלא", "טוב", "אמאי", "לא", "אלא", "ש\"מ", "טובתן", "של", "רשעים", "רעה", "היא", "אצל", "צדיקים"]
def paragraph2 : List String := ["בשלמא", "התם", "דלמא", "מדכר", "ליה", "שמא", "דעבודת", "כוכבים", "אלא", "הכא", "מאי", "רעה", "איכא"]
def paragraph3 : List String := ["דקא", "שדי", "בה", "זוהמא", "דא\"ר", "יוחנן", "בשעה", "שבא", "נחש", "על", "חוה", "הטיל", "בה", "זוהמא", "ישראל", "שעמדו", "על", "הר", "סיני", "פסקה", "זוהמתן", "עובדי", "כוכבים", "שלא", "עמדו", "בהר", "סיני", "לא", "פסקה", "זוהמתן:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev allowedSpeech2223 (good bad : Bool) := !good && !bad
abbrev filthRemains2223 (stoodAtSinai : Bool) := !stoodAtSinai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 51).take 1 = ["יוחנן"]) else
  if p = «eve» then decide ((words.drop 56).take 1 = ["חוה"]) else
  if p = «jacob» then decide ((words.drop 13).take 1 = ["יעקב"]) else
  false

theorem textualCase (g b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «eve» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 8).take 9 = ["השמר", "לך", "פן", "תדבר", "עם", "יעקב", "מטוב", "עד", "רע"]) ∧
    (allowedSpeech2223 g b = true ↔ g = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «eve» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 60).take 7 = ["ישראל", "שעמדו", "על", "הר", "סיני", "פסקה", "זוהמתן"]) ∧
    (filthRemains2223 true = false ∧ filthRemains2223 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRighteousAndTheSerpent
