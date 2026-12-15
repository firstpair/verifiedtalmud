import VerifiedTalmud.Catalog
/-! 43a:6–9. Model three independent reasons for continued availability, namely insubstantial sparks, a removable support, and usable water. Test each reason alone. Twilight means occupation throughout the twilight period, following Rabbi Abbahu. -/
namespace Talmud.SparksSupportsAndTheChickBasket
open Catalog

def paragraph6 : List String := ["נותנין", "כלי", "תחת", "הנר", "לקבל", "ניצוצות", "א\"ר", "הונא", "בריה", "דרב", "יהושע", "ניצוצות", "אין", "בהן", "ממש"]
def paragraph7 : List String := ["וכן", "קורה", "שנשברה", "סומכין", "אותה", "בספסל", "או", "בארוכות", "המטה", "דרפי", "דאי", "בעי", "שקיל", "ליה"]
def paragraph8 : List String := ["נותנין", "כלי", "תחת", "הדלף", "בשבת", "בדלף", "הראוי"]
def paragraph9 : List String := ["כופין", "את", "הסל", "לפני", "האפרוחין", "שיעלו", "וירדו", "קסבר", "מותר", "לטלטלו", "והתניא", "אסור", "לטלטלו", "בעודן", "עליו", "והתניא", "אע\"פ", "שאין", "עודן", "עליו", "אסור", "א\"ר", "אבהו", "בעודן", "עליו", "כל", "בין", "השמשות", "מיגו", "דאיתקצאי", "לבין", "השמשות", "איתקצאי", "לכולי", "יומא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev blocked (now twilight : Bool) := now || twilight
abbrev prevented (substantial usable loose : Bool) := substantial && !usable && !loose

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 7).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbi-abahu» then decide ((words.drop 57).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 4 = ["ניצוצות", "אין", "בהן", "ממש"] ∧
     (words.drop 24).take 5 = ["דרפי", "דאי", "בעי", "שקיל", "ליה"] ∧
     (words.drop 34).take 2 = ["בדלף", "הראוי"]) ∧
    (prevented false false false = false ∧ prevented true false true = false ∧ prevented true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 49).take 2 = ["בעודן", "עליו"] ∧
     (words.drop 59).take 12 = ["בעודן", "עליו", "כל", "בין", "השמשות", "מיגו", "דאיתקצאי", "לבין", "השמשות", "איתקצאי", "לכולי", "יומא"]) ∧
    (blocked false t = t ∧ blocked true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SparksSupportsAndTheChickBasket
