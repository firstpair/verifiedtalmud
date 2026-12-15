import VerifiedTalmud.Catalog
/-! 63a:22–23. Rabbi Dosa derives that the mourners’ first meal is not served for those executed by the court. Plain Rabbi Dosa of the baraita is entered as rabbi-dosa. The first flag marks a judge of the Sanhedrin, the second that it executed someone that day. Rabbi Akiva derives that such a Sanhedrin tastes nothing all that day. -/
namespace Talmud.NoMealForTheExecuted
open Catalog

def paragraph22 : List String := ["רבי", "דוסא", "אומר", "מניין", "שאין", "מברין", "על", "הרוגי", "ב\"ד", "ת\"ל", "לא", "תאכלו", "על", "הדם"]
def paragraph23 : List String := ["ר'", "עקיבא", "אומר", "מנין", "לסנהדרין", "שהרגו", "את", "הנפש", "שאין", "טועמין", "כלום", "כל", "אותו", "היום", "ת\"ל", "לא", "תאכלו", "על", "הדם"]

def words : List String := paragraph22 ++ paragraph23
abbrev mourningMeal (died executedByCourt : Bool) : Bool := died && !executedByCourt
abbrev judgesMayEat (sanhedrinJudge executedToday : Bool) : Bool := !(sanhedrinJudge && executedToday)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 0).take 3 = ["רבי", "דוסא", "אומר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 14).take 3 = ["ר'", "עקיבא", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 5 = ["שאין", "מברין", "על", "הרוגי", "ב\"ד"]) ∧
    (mourningMeal true true = false ∧ mourningMeal true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 11 = ["מנין", "לסנהדרין", "שהרגו", "את", "הנפש", "שאין", "טועמין", "כלום", "כל", "אותו", "היום"]) ∧
    (judgesMayEat true true = false ∧ judgesMayEat j false = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.NoMealForTheExecuted
