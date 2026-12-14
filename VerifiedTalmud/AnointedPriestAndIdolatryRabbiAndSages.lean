import VerifiedTalmud.Catalog
/-! 7b:19–20. The first flag selects Rabbi’s view; the second says his act followed an erroneous ruling of his own. Rabbi reads “when he sins unwittingly” as requiring only an unwitting act. The Rabbis exclude the anointed priest from the plain unwitting-act rule, since his sin offering always requires an erroneous ruling. -/
namespace Talmud.AnointedPriestAndIdolatryRabbiAndSages
open Catalog

def paragraph19 : List String := ["מ\"ט", "דרבי", "אמר", "קרא", "וכפר", "הכהן", "על", "הנפש", "השוגגת", "בחטאה", "בשגגה", "הנפש", "זה", "משיח", "השוגגת", "זה", "נשיא", "בחטאה", "בשגגה", "רבי", "סבר", "חטא", "זה", "בשגגה", "יהא"]
def paragraph20 : List String := ["ורבנן", "סברי", "מי", "שחטאתו", "בשגגה", "יצא", "משיח", "שאין", "חטאתו", "בשגגה", "אלא", "בהעלם", "דבר"]

def words : List String := paragraph19 ++ paragraph20
abbrev anointedBringsOffering (rabbiView erroneousRuling : Bool) : Bool := rabbiView || erroneousRuling

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 3 = ["דרבי", "אמר", "קרא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 19).take 6 = ["רבי", "סבר", "חטא", "זה", "בשגגה", "יהא"]) ∧
    (anointedBringsOffering true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 30).take 8 = ["יצא", "משיח", "שאין", "חטאתו", "בשגגה", "אלא", "בהעלם", "דבר"]) ∧
    (anointedBringsOffering false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AnointedPriestAndIdolatryRabbiAndSages
