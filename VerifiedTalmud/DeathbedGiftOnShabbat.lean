import VerifiedTalmud.Catalog
/-! 156b:7–9. The flag marks Shabbat. Rabbi Eliezer upholds it only on Shabbat, when he cannot write; Rabbi Yehoshua upholds it on weekdays too, by inference. The first flag marks one able to write, the second Rabbi Meir’s report. In the mishna (Rabbi Yehuda’s report) the gift stands when he cannot write; in Rabbi Meir’s it stands when he can. -/
namespace Talmud.DeathbedGiftOnShabbat
open Catalog

def paragraph7 : List String := ["מתני׳", "רבי", "אליעזר", "אומר", "בשבת", "דבריו", "קיימין", "מפני", "שאין", "יכול", "לכתוב", "אבל", "לא", "בחול", "רבי", "יהושע", "אומר", "בשבת", "אמרו", "קל", "וחומר", "בחול"]
def paragraph8 : List String := ["כיוצא", "בו", "זכין", "לקטן", "ואין", "זכין", "לגדול", "דברי", "רבי", "אליעזר", "רבי", "יהושע", "אומר", "לקטן", "אמרו", "קל", "וחומר", "לגדול:"]
def paragraph9 : List String := ["גמ׳", "מתני'", "מני", "רבי", "יהודה", "היא", "דתניא", "רבי", "מאיר", "אומר", "ר'", "אליעזר", "אומר", "בחול", "דבריו", "קיימין", "מפני", "שיכול", "לכתוב", "אבל", "לא", "בשבת"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev standsV (p : Person) (shabbat : Bool) : Bool := if p = «rabbi-eliezer-b-hyrcanus» then shabbat else true
abbrev standsBy (canWrite viaMeir : Bool) := if viaMeir then canWrite else !canWrite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 4 = ["רבי", "אליעזר", "אומר", "בשבת"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 14).take 4 = ["רבי", "יהושע", "אומר", "בשבת"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 42).take 4 = ["מני", "רבי", "יהודה", "היא"]) else
  if p = «rabbi-meir» then decide ((words.drop 47).take 3 = ["רבי", "מאיר", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 7 = ["מפני", "שאין", "יכול", "לכתוב", "אבל", "לא", "בחול"]) ∧
    (standsV «rabbi-eliezer-b-hyrcanus» s = s ∧ standsV «rabbi-yehoshua-b-hananyah» s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 53).take 9 = ["בחול", "דבריו", "קיימין", "מפני", "שיכול", "לכתוב", "אבל", "לא", "בשבת"]) ∧
    (standsBy c true = c ∧ standsBy c false = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DeathbedGiftOnShabbat
