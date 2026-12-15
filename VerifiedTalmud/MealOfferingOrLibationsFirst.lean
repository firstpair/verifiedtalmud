import VerifiedTalmud.Catalog
/-! 44b:3–5. After the animal comes the meal offering and then the libations. Rabbi puts the libations right after the animal and the meal offering last. Zeiri, who teaches that libations are consecrated only by the slaughter, is cited in the third paragraph. -/
namespace Talmud.MealOfferingOrLibationsFirst
open Catalog

def paragraph3 : List String := ["גמ׳", "ת\"ר", "(במדבר", "כט,", "יח)", "ומנחתם", "ונסכיהם", "הבא", "מנחה", "ואחר", "כך", "הבא", "נסכים", "רבי", "אומר", "זבח", "ונסכים", "הבא", "זבח", "ואחר", "כך", "הבא", "נסכים"]
def paragraph4 : List String := ["ורבי", "נמי", "הכתיב", "ומנחתם", "ונסכיהם", "ההוא", "מיבעי", "למנחתם", "ונסכיהם", "בלילה", "ומנחתם", "ונסכיהם", "אפילו", "למחר"]
def paragraph5 : List String := ["ורבנן", "נמי", "הכתיב", "זבח", "ונסכים", "ההוא", "מיבעי", "ליה", "לכדזעירי", "דאמר", "זעירי", "אין", "נסכים", "מתקדשין", "אלא", "בשחיטת", "הזבח"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev order (rabbi : Bool) : List String := if rabbi then ["animal","libations","meal"] else ["animal","meal","libations"]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 13).take 2 = ["רבי", "אומר"]) else
  if p = «zeiri» then decide ((words.drop 47).take 1 = ["זעירי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 7).take 6 = ["הבא", "מנחה", "ואחר", "כך", "הבא", "נסכים"]) ∧
    (order false = ["animal","meal","libations"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 17).take 6 = ["הבא", "זבח", "ואחר", "כך", "הבא", "נסכים"]) ∧
    ((order true).length = 3 ∧ (order true).head? = some "animal" ∧ order true ≠ order false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MealOfferingOrLibationsFirst
