import VerifiedTalmud.Catalog
/-! 19a:3. The first flag says the ruling follows Rabbi Yehuda, the second that the blood has been sprinkled. Rabbi Shimon says misuse occurs as soon as he takes it out. Rabbi Shimon of this baraita is taken as the Tanna Rabbi Shimon bar Yoḥai. Not until the blood is sprinkled. -/
namespace Talmud.MisuseBeforeTheBloodIsSprinkled
open Catalog

def words : List String := ["ושקל", "שקלו", "והביא", "חטאתו", "ואשמו", "מן", "ההקדש", "כיון", "שהוציא", "מעל", "דברי", "ר'", "שמעון", "רבי", "יהודה", "אומר", "עד", "שיזרוק", "הדם", "מנין", "ת\"ל", "(ויקרא", "ה,", "טו)", "תמעול", "מעל", "מכל", "מקום"]

abbrev misuseIncurred (yehudaView bloodSprinkled : Bool) : Bool := !yehudaView || bloodSprinkled

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 3 = ["דברי", "ר'", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 6 = ["כיון", "שהוציא", "מעל", "דברי", "ר'", "שמעון"]) ∧
    (misuseIncurred false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (x : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 6 = ["רבי", "יהודה", "אומר", "עד", "שיזרוק", "הדם"]) ∧
    (misuseIncurred true false = false ∧ misuseIncurred true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.MisuseBeforeTheBloodIsSprinkled
