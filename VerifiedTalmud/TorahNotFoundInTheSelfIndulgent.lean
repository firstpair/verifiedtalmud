import VerifiedTalmud.Catalog
/-! 111a:5. The first flag says the student pampers himself, the second that he studies. Rav quoted the verse on seeing his student wash his hair before sitting to learn. The student, plain Rav Kahana, is left unnamed under the project’s rule. Torah is not found in one who indulges himself while studying it; one who studies without indulgence does find it. -/
namespace Talmud.TorahNotFoundInTheSelfIndulgent
open Catalog

def words : List String := ["חזייה", "דהוה", "קא", "חייף", "רישיה", "וסליק", "ויתיב", "קמיה", "דרב", "א\"ל", "(איוב", "כח,", "יג)", "ולא", "תמצא", "בארץ", "החיים", "א\"ל", "מילט", "קא", "לייטת", "לי", "א\"ל", "קרא", "קאמינא", "לא", "תמצא", "תורה", "במי", "שמחיה", "עצמו", "עליה"]

abbrev torahFound (indulges studies : Bool) : Bool := studies && !indulges

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 2 = ["קמיה", "דרב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 13).take 4 = ["ולא", "תמצא", "בארץ", "החיים"]) ∧
    (torahFound true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 25).take 7 = ["לא", "תמצא", "תורה", "במי", "שמחיה", "עצמו", "עליה"]) ∧
    (torahFound false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TorahNotFoundInTheSelfIndulgent
