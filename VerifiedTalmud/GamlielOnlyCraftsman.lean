import VerifiedTalmud.Catalog
/-! 11b:7–8. Restrict the extension to the listed public occupations. Treat the three stated conditions as a conjunction. Compare the sole-worker condition shared with the earlier examples against the added public case. Other required facts about the earlier work are held fixed. -/
namespace Talmud.GamlielOnlyCraftsman
open Catalog

def paragraph7 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "זיתיו", "הפוכין", "ואין", "שם", "אומן", "אלא", "הוא", "כדו", "לגוף", "ואין", "שם", "אומן", "אלא", "הוא", "פשתנו", "להעלות", "מן", "המשרה", "וצמרו", "להעלות", "מן", "היורה", "ואין", "שם", "אומן", "אלא", "הוא", "הרי", "זה", "יעשה", "בצינעא"]
def paragraph8 : List String := ["יתר", "על", "כן", "אמר", "רבן", "שמעון", "בן", "גמליאל", "אם", "היה", "אומן", "לרבים", "וספר", "ובלן", "לרבים", "והגיע", "עת", "הרגל", "ואין", "שם", "אומן", "אלא", "הוא", "הרי", "זה", "יעשה"]

def words : List String := paragraph7 ++ paragraph8
abbrev extension (communal festival sole : Bool) := communal = true ∧ festival = true ∧ sole = true

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 1 = ["שמעון"]) else
  false

theorem textualCase (p f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 44).take 4 = ["אם", "היה", "אומן", "לרבים"] ∧
     (words.drop 51).take 3 = ["והגיע", "עת", "הרגל"] ∧
     (words.drop 7).take 5 = ["ואין", "שם", "אומן", "אלא", "הוא"]) ∧
    ((extension p f true ∧ ¬ extension p f false) ↔ p = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

theorem consequence (p f s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 32).take 4 = ["הרי", "זה", "יעשה", "בצינעא"] ∧
     (words.drop 36).take 3 = ["יתר", "על", "כן"] ∧
     (words.drop 48).take 3 = ["וספר", "ובלן", "לרבים"]) ∧
    ((s = true ∧ ¬ extension p f s) ↔ s = true ∧ (p = false ∨ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> cases s <;> decide

end Talmud.GamlielOnlyCraftsman
