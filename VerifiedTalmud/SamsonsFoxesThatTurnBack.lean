import VerifiedTalmud.Catalog
/-! 10a:4. The first flag marks an animal that turns back, the second that the Philistines went back on their oath. Given the broken oath, an animal is fitting for the punishment exactly when it turns back, which the fox does. The flags are as before. Rabbi Aivu bar Nagdi cites Rabbi Ḥiyya bar Abba: let the animal that turns back exact payment from the Philistines, who went back on their oath; the measure fits only because they broke it. -/
namespace Talmud.SamsonsFoxesThatTurnBack
open Catalog

def words : List String := ["(שופטים", "טו,", "ד)", "וילך", "שמשון", "וילכד", "שלש", "מאות", "שועלים", "מאי", "שנא", "שועלים", "אמר", "רבי", "איבו", "בר", "נגדי", "א\"ר", "חייא", "בר", "אבא", "אמר", "שמשון", "יבא", "מי", "שחוזר", "לאחוריו", "ויפרע", "מפלשתים", "שחזרו", "בשבועתן"]

abbrev fitting (turnsBack brokeOath : Bool) : Bool := turnsBack && brokeOath

def inPassage (p : Person) : Bool :=
  if p = «samson» then decide ((words.drop 4).take 1 = ["שמשון"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 18).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «samson» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 3).take 9 = ["וילך", "שמשון", "וילכד", "שלש", "מאות", "שועלים", "מאי", "שנא", "שועלים"]) ∧
    (fitting a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «samson» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 23).take 8 = ["יבא", "מי", "שחוזר", "לאחוריו", "ויפרע", "מפלשתים", "שחזרו", "בשבועתן"]) ∧
    (fitting true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SamsonsFoxesThatTurnBack
