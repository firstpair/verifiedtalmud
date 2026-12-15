import VerifiedTalmud.Catalog
/-! 11a:12–13. The first flag marks Rabbi Yose’s view (otherwise Rabbi Yehuda’s), the second labor that prevents a loss. Rav Ashi attributes the two mishnayot to Rabbi Yehuda and Rabbi Yose; Rabbi Yitzhak bar Avdimi says the requirement of a change even for a loss is not Rabbi Yose’s. The Tannaim are taken to be Rabbi Yehuda bar Ilai and Rabbi Yose ben Halafta; the text calls Rabbi Yitzhak bar Avdimi “Rabbi” where the catalog has “Rav”. The flags are as before. Ravina says that we follow Rabbi Yose when we raise the door lintel in the usual manner, since it prevents a loss. -/
namespace Talmud.ChangeOnTheIntermediateDays
open Catalog

def paragraph12 : List String := ["רב", "אשי", "אמר", "הא", "ר'", "יהודה", "הא", "ר'", "יוסי", "דאמר", "ר'", "יצחק", "בר", "אבדימי", "מאן", "תנא", "שינוי", "במועד", "בדבר", "האבד", "דלא", "כר'", "יוסי"]
def paragraph13 : List String := ["אמר", "רבינא", "כמאן", "מדלינן", "האידנא", "קביותא", "דדשא", "בחולא", "דמועדא", "כמאן", "כר'", "יוסי:"]

def words : List String := paragraph12 ++ paragraph13
abbrev needsChange (yose lossMatter : Bool) := !(yose && lossMatter)
abbrev usualManner (yose lossMatter : Bool) := !needsChange yose lossMatter

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 3 = ["הא", "ר'", "יוסי"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 11).take 3 = ["יצחק", "בר", "אבדימי"]) else
  if p = «ravina-(i)» then decide ((words.drop 23).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 14).take 9 = ["מאן", "תנא", "שינוי", "במועד", "בדבר", "האבד", "דלא", "כר'", "יוסי"]) ∧
    (needsChange false true = true ∧ needsChange true true = false ∧ needsChange y false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 25).take 10 = ["כמאן", "מדלינן", "האידנא", "קביותא", "דדשא", "בחולא", "דמועדא", "כמאן", "כר'", "יוסי:"]) ∧
    (usualManner true true = true ∧ usualManner false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ChangeOnTheIntermediateDays
