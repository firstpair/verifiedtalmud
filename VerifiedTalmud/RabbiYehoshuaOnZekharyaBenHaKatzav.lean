import VerifiedTalmud.Catalog
/-! 28a:17–18. The flags mark that the paramour is meant and that the verse says “belly” and “thigh” without “her”. Had it meant her alone it would say her belly and her thigh; the bare words teach two things, including the paramour. Rabbi Yehoshua (ben Ḥananya) reports the exposition of Zekharya ben HaKatzav. The theorem restates the rule of the preceding paragraph. -/
namespace Talmud.RabbiYehoshuaOnZekharyaBenHaKatzav
open Catalog

def paragraph17 : List String := ["ואימא", "כולי", "להכי", "הוא", "דאתא", "אם", "כן", "לכתוב", "בטנו", "ויריכו", "מאי", "בטן", "וירך", "ש\"מ", "תרתי"]
def paragraph18 : List String := ["א\"ר", "יהושע", "כך", "היה", "דורש", "זכריה", "כו'"]

def words : List String := paragraph17 ++ paragraph18
abbrev waterEvaluates (paramour bellyAndThighInClause : Bool) : Bool := paramour && bellyAndThighInClause

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 16).take 1 = ["יהושע"]) else
  if p = «rabbi-zechariah-b-hakatzav» then decide ((words.drop 20).take 1 = ["זכריה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-zechariah-b-hakatzav» = true ∧
     (words.drop 5).take 5 = ["אם", "כן", "לכתוב", "בטנו", "ויריכו"]) ∧
    (waterEvaluates true true = true ∧ waterEvaluates p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-zechariah-b-hakatzav» = true ∧
     (words.drop 15).take 6 = ["א\"ר", "יהושע", "כך", "היה", "דורש", "זכריה"]) ∧
    (waterEvaluates true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RabbiYehoshuaOnZekharyaBenHaKatzav
