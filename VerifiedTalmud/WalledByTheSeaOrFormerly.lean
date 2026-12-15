import VerifiedTalmud.Catalog
/-! 32a:11–12. The first flag marks a built wall, the second a wall it once had. Tiberias, whose wall is the sea, has neither, so it is excluded. A city that had a wall before counts even if it has none now. The catalog has no entry for Rabbi Eliezer bar Yosei (רבי אליעזר בר יוסי), so he is not named. -/
namespace Talmud.WalledByTheSeaOrFormerly
open Catalog

def paragraph11 : List String := ["גמ׳", "ת\"ר", "חומה", "ולא", "שור", "איגר", "סביב", "פרט", "לטבריה", "שימה", "חומתה"]
def paragraph12 : List String := ["רבי", "אליעזר", "בר", "יוסי", "אומר", "(ויקרא", "כה,", "ל)", "אשר", "לוא", "חומה", "אע\"פ", "שאין", "לו", "עכשיו", "והיה", "לו", "קודם", "לכן:"]

def words : List String := paragraph11 ++ paragraph12
abbrev walledCity (builtWall formerlyWalled : Bool) : Bool := builtWall || formerlyWalled

theorem textualCase  :
    ((words.drop 7).take 4 = ["פרט", "לטבריה", "שימה", "חומתה"]) ∧
    (walledCity false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 19).take 3 = ["אשר", "לוא", "חומה"]) ∧
    (walledCity w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WalledByTheSeaOrFormerly
