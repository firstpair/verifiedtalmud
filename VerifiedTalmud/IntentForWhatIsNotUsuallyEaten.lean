import VerifiedTalmud.Catalog
/-! 28a:3–5. First flag: the item intended is one usually eaten; second: the view of Rabbi Eliezer. The Rabbis deem the offering fit; Rabbi Eliezer disqualifies it. The same flags. The latter clause, where only usual food counts, follows the Rabbis; the first follows Rabbi Eliezer. -/
namespace Talmud.IntentForWhatIsNotUsuallyEaten
open Catalog

def paragraph3 : List String := ["דתנן", "השוחט", "את", "הזבח", "לאכול", "דבר", "שאין", "דרכו", "לאכול", "להקטיר", "דבר", "שאין", "דרכו", "להקטיר", "כשר", "ור\"א", "פוסל"]
def paragraph4 : List String := ["במאי", "אוקימתא", "כר\"א", "אימא", "סיפא", "זה", "הכלל", "כל", "השוחט", "והמקבל", "והמוליך", "והזורק", "לאכול", "דבר", "שדרכו", "לאכול", "ולהקטיר", "דבר", "שדרכו", "להקטיר"]
def paragraph5 : List String := ["דבר", "שדרכו", "לאכול", "אין", "שאין", "דרכו", "לאכול", "לא", "אתאן", "לרבנן", "רישא", "ר'", "אליעזר", "וסיפא", "רבנן", "אמר", "ליה", "אין"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev disqualified (usuallyEaten eliezerView : Bool) : Bool := usuallyEaten || eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 49).take 1 = ["אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 3 = ["כשר", "ור\"א", "פוסל"]) ∧
    (disqualified false false = false ∧ disqualified false true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 47).take 5 = ["רישא", "ר'", "אליעזר", "וסיפא", "רבנן"]) ∧
    (disqualified true e = true ∧ disqualified false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.IntentForWhatIsNotUsuallyEaten
