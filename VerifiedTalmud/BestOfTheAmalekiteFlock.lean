import VerifiedTalmud.Catalog
/-! 24b:1–2. The flags mark an animal from a gentile and one the gentile bought from a Jew. Yitro bought his animals from a Jew, so they were acceptable. The flags mark offering from the proceeds and offering the animal itself. “The best” is its value: the animals were to be sold and the money used for offerings. -/
namespace Talmud.BestOfTheAmalekiteFlock
open Catalog

def paragraph1 : List String := ["יתרו", "לאחר", "מתן", "תורה", "הוה", "מאי", "איכא", "למימר", "אלא", "יתרו", "מישראל", "זבן"]
def paragraph2 : List String := ["ת\"ש", "(שמואל", "א", "טו,", "טו)", "ויאמר", "שאול", "מעמלקי", "הביאום", "אשר", "חמל", "העם", "על", "מיטב", "הצאן", "והבקר", "(המשנים", "והכרים", "ועל", "כל", "הצאן)", "למען", "זבוח", "לה'", "אלהיך", "מאי", "מיטב", "דמי", "מיטב"]

def words : List String := paragraph1 ++ paragraph2
abbrev acceptable (fromGentile boughtFromJew : Bool) : Bool := !fromGentile || boughtFromJew
abbrev offered (proceeds animalItself : Bool) : Bool := proceeds && !animalItself

def inPassage (p : Person) : Bool :=
  if p = «yitro» then decide ((words.drop 0).take 1 = ["יתרו"]) else
  if p = «king-saul» then decide ((words.drop 18).take 1 = ["שאול"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «yitro» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 8).take 4 = ["אלא", "יתרו", "מישראל", "זבן"]) ∧
    (acceptable true true = true ∧ acceptable true false = false ∧ acceptable false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «yitro» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 37).take 4 = ["מאי", "מיטב", "דמי", "מיטב"]) ∧
    (offered true false = true ∧ offered p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BestOfTheAmalekiteFlock
