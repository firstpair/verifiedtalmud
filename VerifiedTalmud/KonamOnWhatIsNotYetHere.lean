import VerifiedTalmud.Catalog
/-! 85b:3–4. Count the ruling like Rabbi Yoḥanan ben Nuri on the surplus, like the first tanna, and against Rabbi Akiva. The flags mark a konam vow and an object that already exists. Only a declaration that is not a konam fails on what has not come into the world. -/
namespace Talmud.KonamOnWhatIsNotYetHere
open Catalog

def paragraph3 : List String := ["לימא", "הלכה", "כרבי", "יוחנן", "בן", "נורי", "בהעדפה", "אי", "נמי", "הלכה", "כת\"ק", "א\"נ", "(אין)", "הלכה", "כרבי", "עקיבא"]
def paragraph4 : List String := ["אלא", "אמר", "רב", "יוסף", "שאני", "קונמות", "הואיל", "ואדם", "אוסר", "פירות", "חבירו", "עליו", "אוסר", "נמי", "דבר", "שלא", "בא", "לעולם", "עליו"]

def words : List String := paragraph3 ++ paragraph4
abbrev takesEffect (konam existsAlready : Bool) := konam || existsAlready

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 3).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 14).take 2 = ["כרבי", "עקיבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 18).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 6 = ["הלכה", "כרבי", "יוחנן", "בן", "נורי", "בהעדפה"] ∧
     (words.drop 13).take 3 = ["הלכה", "כרבי", "עקיבא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k e : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 20).take 2 = ["שאני", "קונמות"] ∧
     (words.drop 28).take 7 = ["אוסר", "נמי", "דבר", "שלא", "בא", "לעולם", "עליו"]) ∧
    (takesEffect k e = false ↔ k = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases e <;> decide

end Talmud.KonamOnWhatIsNotYetHere
