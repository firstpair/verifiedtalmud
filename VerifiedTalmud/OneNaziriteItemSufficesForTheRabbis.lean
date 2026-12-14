import VerifiedTalmud.Catalog
/-! 3b:10–12. The first flag marks a vow from all the items, the second Rabbi Shimon’s view. For the Rabbis one item suffices; Rabbi Shimon requires a vow from all of them. The first flag marks optional wine, the second wine of a commandment such as kiddush and havdala. Wine of a commandment is forbidden to a nazirite like optional wine. -/
namespace Talmud.OneNaziriteItemSufficesForTheRabbis
open Catalog

def paragraph10 : List String := ["גמ׳", "מתני'", "דלא", "כר'", "שמעון", "דתניא", "ר\"ש", "אומר", "אינו", "חייב", "עד", "שידור", "מכולם", "ורבנן", "אמרי", "אפילו", "לא", "נזר", "אלא", "בחד", "מנהון", "הוי", "נזיר"]
def paragraph11 : List String := ["מ\"ט", "דר\"ש", "אמר", "קרא", "(במדבר", "ו,", "ד)", "מכל", "אשר", "יעשה", "מגפן", "היין", "מחרצנים", "ועד", "זג", "ורבנן", "מ\"ט", "אמר", "קרא", "(במדבר", "ו,", "ג)", "מיין", "ושכר", "יזיר"]
def paragraph12 : List String := ["ור'", "שמעון", "נמי", "הכתיב", "מיין", "ושכר", "יזיר", "ההוא", "מיבעי", "ליה", "לאסור", "יין", "מצוה", "כיין", "הרשות"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev nazirite (allItems shimonView : Bool) := allItems || !shimonView
abbrev forbiddenToNazir (optionalWine commandedWine : Bool) := optionalWine || commandedWine

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 48).take 3 = ["ור'", "שמעון", "נמי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 8 = ["אפילו", "לא", "נזר", "אלא", "בחד", "מנהון", "הוי", "נזיר"]) ∧
    (nazirite false false = true ∧ nazirite false true = false ∧ nazirite true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 58).take 5 = ["לאסור", "יין", "מצוה", "כיין", "הרשות"]) ∧
    (forbiddenToNazir false true = true ∧ forbiddenToNazir true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OneNaziriteItemSufficesForTheRabbis
