import VerifiedTalmud.Catalog
/-! 28a:10–11. The first flag marks that the east appears lit, the second that the light is only moonlight. They asked whether all the east was lit as far as Hebron because once moonlight was taken for dawn and the offering was slaughtered too early. The mishna’s מתיא בן שמואל is taken to be the catalog’s Mathatias ben Samuel (מתתיא בן שמואל), the appointee over the lots. The first flag marks defecation (“covering the feet”), the second urination. The rule in the Temple was immersion after the first and washing of hands and feet after the second. -/
namespace Talmud.LightAsFarAsHebron
open Catalog

def paragraph10 : List String := ["מתני׳", "אמר", "להם", "הממונה", "צאו", "וראו", "אם", "הגיע", "זמן", "השחיטה", "אם", "הגיע", "הרואה", "אומר", "ברקאי", "מתיא", "בן", "שמואל", "אומר", "האיר", "פני", "כל", "המזרח", "עד", "שבחברון", "והוא", "אומר", "הן", "ולמה", "הוצרכו", "לכך", "שפעם", "אחת", "עלה", "מאור", "הלבנה", "ודימו", "שהאיר", "מזרח", "ושחטו", "את", "התמיד", "והוציאוהו", "לבית", "השריפה"]
def paragraph11 : List String := ["הורידו", "כ\"ג", "לבית", "הטבילה", "זה", "הכלל", "היה", "במקדש", "כל", "המיסך", "את", "רגליו", "טעון", "טבילה", "וכל", "המטיל", "מים", "טעון", "קידוש", "ידים", "ורגלים"]

def words : List String := paragraph10 ++ paragraph11
abbrev maySlaughter (eastLit onlyMoonlight : Bool) := eastLit && !onlyMoonlight
abbrev purification (coveredFeet urinated : Bool) : String := if coveredFeet then "immersion" else if urinated then "washing hands and feet" else "none"

def inPassage (p : Person) : Bool :=
  if p = «mathatias-b-samuel» then decide ((words.drop 15).take 3 = ["מתיא", "בן", "שמואל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «mathatias-b-samuel» = true ∧
     (words.drop 19).take 6 = ["האיר", "פני", "כל", "המזרח", "עד", "שבחברון"]) ∧
    (maySlaughter true false = true ∧ maySlaughter true true = false ∧ maySlaughter false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (u : Bool) :
    (inPassage «mathatias-b-samuel» = true ∧
     (words.drop 53).take 13 = ["כל", "המיסך", "את", "רגליו", "טעון", "טבילה", "וכל", "המטיל", "מים", "טעון", "קידוש", "ידים", "ורגלים"]) ∧
    (purification true u = "immersion" ∧ purification false true = "washing hands and feet") := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.LightAsFarAsHebron
