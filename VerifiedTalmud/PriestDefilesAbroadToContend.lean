import VerifiedTalmud.Catalog
/-! 47a:21–22. Like rescuing. May defile abroad to contend. -/
namespace Talmud.PriestDefilesAbroadToContend
open Catalog

def paragraph21 : List String := ["אלא", "מהא", "דתניא", "הולכין", "ליריד", "של", "נכרים", "ולוקחים", "מהן", "בהמה", "ועבדים", "ושפחות", "בתים", "שדות", "וכרמים", "וכותב", "ומעלה", "בערכאות", "שלהן", "מפני", "שהוא", "כמציל", "מידן"]
def paragraph22 : List String := ["ואם", "היה", "כהן", "מטמא", "בחוצה", "לארץ", "לדון", "ולערער", "עמהן", "וכשם", "שמטמא", "בחוצה", "לארץ", "כך", "מטמא", "בבית", "הקברות"]

def words : List String := paragraph21 ++ paragraph22
abbrev defiles3701 : Bool := true

theorem textualCase  :
    ((words.drop 19).take 4 = ["מפני", "שהוא", "כמציל", "מידן"]) ∧
    (defiles3701 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 9 = ["ואם", "היה", "כהן", "מטמא", "בחוצה", "לארץ", "לדון", "ולערער", "עמהן"]) ∧
    (defiles3701 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestDefilesAbroadToContend
