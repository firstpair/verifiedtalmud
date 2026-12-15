import VerifiedTalmud.Catalog
/-! 22a:1–2. Track the writing system and language separately. The later name Ashurit concerns the script. Count both reading and communicating the interpretation to the king as necessary for the full task. -/
namespace Talmud.ScriptLanguageAndReadingTheInscription
open Catalog

def paragraph1 : List String := ["(עזרא", "ד,", "ז)", "וכתב", "הנשתוון", "כתוב", "ארמית", "ומתורגם", "ארמית", "וכתיב", "(דניאל", "ה,", "ח)", "לא", "כהלין", "כתבא", "למיקרא", "ופשרא", "להודעא", "למלכא", "וכתיב", "(דברים", "יז,", "יח)", "וכתב", "את", "משנה", "התורה", "הזאת", "כתב", "הראוי", "להשתנות"]
def paragraph2 : List String := ["למה", "נקרא", "אשורית", "שעלה", "עמהם", "מאשור"]

def words : List String := paragraph1 ++ paragraph2
abbrev letter (script language : Bool) := script && language
abbrev solved (read explain : Bool) := read && explain

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((words.drop 0).take 1 = ["(עזרא"]) else
  if p = «daniel» then decide ((words.drop 10).take 1 = ["(דניאל"]) else
  false

theorem textualCase (s language : Bool) :
    (inPassage «ezra» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 3).take 6 = ["וכתב", "הנשתוון", "כתוב", "ארמית", "ומתורגם", "ארמית"]) ∧
    (language ≠ letter s language ↔ language = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases language <;> decide

theorem consequence (e : Bool) :
    (inPassage «ezra» = true ∧
     inPassage «daniel» = true ∧
     (words.drop 13).take 7 = ["לא", "כהלין", "כתבא", "למיקרא", "ופשרא", "להודעא", "למלכא"]) ∧
    (solved false e = false ∧ solved true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ScriptLanguageAndReadingTheInscription
