import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 39a:9. Take the division into upper and lower domains as the interlocutor’s premise. Hurmiz is assigned the upper part and Ahurmiz the lower. Model passage as requiring permission whenever the two domains differ. Ameimar asks how that permission would be obtained. -/
namespace Talmud.AmeimarsQuestionAboutTheTwoDomains
open Catalog

def words : List String := ["א\"ל", "ההוא", "אמגושא", "לאמימר", "מפלגך", "לעילאי", "דהורמיז", "מפלגך", "לתתאי", "דאהורמיז", "א\"ל", "א\"כ", "היכי", "שביק", "ליה", "אהורמיז", "להורמיז", "לעבורי", "מיא", "בארעיה"]

abbrev ruler106 (upper : Bool) := if upper then «hurmiz-sanhedrin» else «ahurmiz-sanhedrin»
abbrev crosses106 (a b : Bool) := decide (ruler106 a ≠ ruler106 b)

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 3).take 1 = ["לאמימר"]) else
  if p = «hurmiz-sanhedrin» then decide ((words.drop 6).take 1 = ["דהורמיז"]) else
  if p = «ahurmiz-sanhedrin» then decide ((words.drop 9).take 1 = ["דאהורמיז"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «hurmiz-sanhedrin» = true ∧
     inPassage «ahurmiz-sanhedrin» = true ∧
     (words.drop 4).take 6 = ["מפלגך", "לעילאי", "דהורמיז", "מפלגך", "לתתאי", "דאהורמיז"]) ∧
    (crosses106 a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (permission : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «hurmiz-sanhedrin» = true ∧
     inPassage «ahurmiz-sanhedrin» = true ∧
     (words.drop 12).take 8 = ["היכי", "שביק", "ליה", "אהורמיז", "להורמיז", "לעבורי", "מיא", "בארעיה"]) ∧
    ((!crosses106 true false || permission) = true ↔ permission = true) := by
  refine ⟨by decide, ?_⟩
  cases permission <;> decide

end Talmud.AmeimarsQuestionAboutTheTwoDomains
