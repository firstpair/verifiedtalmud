import VerifiedTalmud.Catalog
/-! 54b:7–8. The first flag marks Beit Hillel’s view, the second second tithe itself. Second tithe has the added fifth and removal; Beit Hillel derive the fourth-year vineyard from it through “holy”, “holy”, while Beit Shammai do not. The first flag marks the view that second tithe is sacred property (Rabbi Meir), the second Beit Hillel. If tithe were ordinary property, as Rabbi Yehuda holds, the gleanings for the poor would apply and not all would go to the winepress; so Beit Hillel follow Rabbi Meir. ר״מ is Rabbi Meir. -/
namespace Talmud.FourthYearVineyardLikeSacredTithe
open Catalog

def paragraph7 : List String := ["מ\"ט", "דב\"ה", "גמרי", "(ויקרא", "יט,", "כד)", "קודש", "(ויקרא", "כז,", "לב)", "קודש", "ממעשר", "מה", "מעשר", "יש", "לו", "חומש", "ויש", "לו", "ביעור", "אף", "כרם", "רבעי", "יש", "לו", "חומש", "ויש", "לו", "ביעור", "וב\"ש", "לא", "גמרי", "קודש", "קודש", "ממעשר"]
def paragraph8 : List String := ["וב\"ה", "אומרים", "כמעשר", "כמאן", "סבירא", "להו", "אי", "כר'", "יהודה", "אמאי", "כולו", "לגת", "האמר", "מעשר", "ממון", "הדיוט", "הוא", "אלא", "לאו", "כר\"מ"]

def words : List String := paragraph7 ++ paragraph8
abbrev hasFifth (hillel tithe : Bool) : Bool := tithe || hillel
abbrev allToPress (titheSacred hillel : Bool) : Bool := hillel && titheSacred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 52).take 3 = ["אלא", "לאו", "כר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 41).take 3 = ["אי", "כר'", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 8 = ["מה", "מעשר", "יש", "לו", "חומש", "ויש", "לו", "ביעור"]) ∧
    (hasFifth h true = true ∧ hasFifth true false = true ∧ hasFifth false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 44).take 3 = ["אמאי", "כולו", "לגת"]) ∧
    (allToPress false true = false ∧ allToPress true true = true ∧ allToPress t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FourthYearVineyardLikeSacredTithe
