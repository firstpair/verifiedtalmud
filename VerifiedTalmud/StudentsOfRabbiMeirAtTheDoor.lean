import VerifiedTalmud.Catalog
/-! 52b:13–14. A priest who betroths with his portion, whether of most holy or of lesser offerings, does not betroth. The first flag marks most holy offerings; the second that a woman enters the courtyard where they are eaten. Rabbi Yehuda objected that the ruling on most holy offerings is pointless: since when does a woman enter the courtyard, where alone they are eaten? Rabbi Yehuda, a colleague of Rabbi Meir, is the Tanna Rabbi Yehuda bar Ilai. -/
namespace Talmud.StudentsOfRabbiMeirAtTheDoor
open Catalog

def paragraph13 : List String := ["תנו", "רבנן", "לאחר", "פטירתו", "של", "ר'", "מאיר", "אמר", "להם", "רבי", "יהודה", "לתלמידיו", "אל", "יכנסו", "תלמידי", "רבי", "מאיר", "לכאן", "מפני", "שקנתרנים", "הם", "ולא", "ללמוד", "תורה", "הם", "באים", "אלא", "לקפחני", "בהלכות", "הם", "באים", "דחק", "סומכוס", "ונכנס", "אמר", "להם", "כך", "שנה", "לי", "ר'", "מאיר", "המקדש", "בחלקו", "בין", "קדשי", "קדשים", "ובין", "קדשים", "קלים", "לא", "קידש"]
def paragraph14 : List String := ["כעס", "ר'", "יהודה", "עליהם", "אמר", "להם", "לא", "כך", "אמרתי", "לכם", "אל", "יכנסו", "מתלמידי", "ר\"מ", "לכאן", "מפני", "שקנתרנים", "הם", "ולא", "ללמוד", "תורה", "הם", "באים", "אלא", "לקפחני", "בהלכות", "הם", "באים", "וכי", "אשה", "בעזרה", "מנין"]

def words : List String := paragraph13 ++ paragraph14
abbrev canReceive (mostHoly womanInCourt : Bool) := !mostHoly || womanInCourt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 4 = ["אמר", "להם", "רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 37).take 4 = ["שנה", "לי", "ר'", "מאיר"]) else
  if p = «sumkhos» then decide ((words.drop 31).take 3 = ["דחק", "סומכוס", "ונכנס"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 41).take 10 = ["המקדש", "בחלקו", "בין", "קדשי", "קדשים", "ובין", "קדשים", "קלים", "לא", "קידש"]) ∧
    (canReceive true false = false ∧ canReceive false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 79).take 4 = ["וכי", "אשה", "בעזרה", "מנין"]) ∧
    (canReceive m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.StudentsOfRabbiMeirAtTheDoor
