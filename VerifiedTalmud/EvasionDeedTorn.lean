import VerifiedTalmud.Catalog
/-! 79a:1–2. Record the one judge named as tearing it. A true flag marks a deed written to keep property from a husband. -/
namespace Talmud.EvasionDeedTorn
open Catalog

def paragraph1 : List String := ["אתאי", "לקמיה", "דרב", "נחמן", "קרעיה", "ר\"נ", "לשטרא", "אזל", "רב", "ענן", "לקמיה", "דמר", "עוקבא", "א\"ל", "חזי", "מר", "נחמן", "חקלאה", "היכי", "מקרע", "שטרי", "דאינשי", "א\"ל", "אימא", "לי", "איזי", "גופא", "דעובדא", "היכי", "הוה"]
def paragraph2 : List String := ["א\"ל", "הכי", "והכי", "הוה", "א\"ל", "שטר", "מברחת", "קא", "אמרת", "הכי", "א\"ר", "חנילאי", "בר", "אידי", "אמר", "שמואל", "מורה", "הוראה", "אני", "אם", "יבא", "שטר", "מברחת", "לידי", "אקרענו"]

def words : List String := paragraph1 ++ paragraph2
abbrev tear (evasion : Bool) := evasion
abbrev tore (p : Person) : Bool := decide (p = «rav-nachman-b-yaakov»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["דרב", "נחמן"]) else
  if p = «rav-anan» then decide ((words.drop 9).take 1 = ["ענן"]) else
  if p = «mar-ukva» then decide ((words.drop 12).take 1 = ["עוקבא"]) else
  if p = «rav-hanilai-b-idi» then decide ((words.drop 41).take 3 = ["חנילאי", "בר", "אידי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 45).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-anan» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rav-hanilai-b-idi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["אתאי", "לקמיה", "דרב", "נחמן"] ∧
     (words.drop 7).take 6 = ["אזל", "רב", "ענן", "לקמיה", "דמר", "עוקבא"]) ∧
    (tore «rav-nachman-b-yaakov» = true ∧ ∀ p : Person, tore p = true → p = «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

theorem consequence (e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-anan» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rav-hanilai-b-idi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 49).take 6 = ["אם", "יבא", "שטר", "מברחת", "לידי", "אקרענו"]) ∧
    (tear e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EvasionDeedTorn
