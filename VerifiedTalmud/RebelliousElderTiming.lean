import VerifiedTalmud.Catalog
/-! 89a:3. Three courts are named and two are excluded. Let v be the time of the verdict and f the next festival, with the verdict first. The two opinions give the candidates. -/
namespace Talmud.RebelliousElderTiming
open Catalog

def words : List String := ["מתני׳", "אין", "ממיתין", "אותו", "לא", "בבית", "דין", "שבעירו", "ולא", "בבית", "דין", "שביבנה", "אלא", "מעלין", "אותו", "לבית", "דין", "הגדול", "שבירושלים", "ומשמרין", "אותו", "עד", "הרגל", "וממיתין", "אותו", "ברגל", "שנאמר", "(דברים", "יז,", "יג)", "וכל", "העם", "ישמעו", "ויראו", "ולא", "יזידון", "עוד", "דברי", "ר'", "עקיבא", "ר'", "יהודה", "אומר", "אין", "מענין", "את", "דינו", "של", "זה", "אלא", "ממיתין", "אותו", "מיד", "וכותבין", "ושולחין", "שלוחין", "בכל", "המקומות", "איש", "פלוני", "מתחייב", "מיתה", "בבית", "דין:"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 39).take 1 = ["עקיבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 41).take 1 = ["יהודה"]) else
  false

theorem textualCase (c x : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 15 = ["לא", "בבית", "דין", "שבעירו", "ולא", "בבית", "דין", "שביבנה", "אלא", "מעלין", "אותו", "לבית", "דין", "הגדול", "שבירושלים"]) ∧
    (c = 3 → x = 2 → c - x = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v f d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 7 = ["ומשמרין", "אותו", "עד", "הרגל", "וממיתין", "אותו", "ברגל"] ∧
     (words.drop 43).take 10 = ["אין", "מענין", "את", "דינו", "של", "זה", "אלא", "ממיתין", "אותו", "מיד"]) ∧
    (v < f → (d = v ∨ d = f) → (d < f ↔ d = v)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RebelliousElderTiming
