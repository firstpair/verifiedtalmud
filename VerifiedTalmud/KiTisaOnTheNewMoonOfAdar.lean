import VerifiedTalmud.Catalog
/-! 29b:20–21. The flag marks the communities of Eretz Yisrael, who complete the Torah in three years rather than one. The flags mark the New Moon of Adar and Shabbat. Together they call for Ki Tisa, with the haftara about Jehoiada the priest. -/
namespace Talmud.KiTisaOnTheNewMoonOfAdar
open Catalog

def paragraph20 : List String := ["אלא", "למ\"ד", "צו", "את", "קרבני", "מי", "מתרמי", "בההוא", "זימנא", "אין", "לבני", "מערבא", "דמסקי", "לדאורייתא", "בתלת", "שנין"]
def paragraph21 : List String := ["תניא", "כוותיה", "דשמואל", "ר\"ח", "אדר", "שחל", "להיות", "בשבת", "קורין", "כי", "תשא", "ומפטירין", "ביהוידע", "הכהן"]

def words : List String := paragraph20 ++ paragraph21
abbrev readsKiTisa (newMoonOfAdar onShabbat : Bool) : Bool := newMoonOfAdar && onShabbat
abbrev cycleYears (west : Bool) : Nat := if west then 3 else 1

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 1 = ["דשמואל"]) else
  if p = «yehoyada» then decide ((words.drop 28).take 2 = ["ביהוידע", "הכהן"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «yehoyada» = true ∧
     (words.drop 12).take 4 = ["דמסקי", "לדאורייתא", "בתלת", "שנין"]) ∧
    (cycleYears true = 3 ∧ cycleYears false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «yehoyada» = true ∧
     (words.drop 21).take 9 = ["שחל", "להיות", "בשבת", "קורין", "כי", "תשא", "ומפטירין", "ביהוידע", "הכהן"]) ∧
    (readsKiTisa true true = true ∧ readsKiTisa a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.KiTisaOnTheNewMoonOfAdar
