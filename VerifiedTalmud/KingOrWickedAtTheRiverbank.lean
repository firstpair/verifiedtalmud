import VerifiedTalmud.Catalog
/-! 102a:11. The flags mark that Pharaoh is a king, that he is wicked, and whose view is followed. Reish Lakish (ר"ל): he is a king, be courteous; Rabbi Yoḥanan: he is wicked, be bold. For Pharaoh, both king and wicked, they differ. The flags mark whether the attributions are reversed and whether the speaker is Reish Lakish. After the reversal it is Rabbi Yoḥanan who calls Pharaoh a king. -/
namespace Talmud.KingOrWickedAtTheRiverbank
open Catalog

def words : List String := ["ומי", "אמר", "ר\"ל", "הכי", "והכתיב", "(שמות", "ז,", "טו)", "ונצבת", "לקראתו", "על", "שפת", "היאור", "ואמר", "ר\"ל", "מלך", "הוא", "והסביר", "לו", "פנים", "ורבי", "יוחנן", "אמר", "רשע", "הוא", "והעיז", "פניך", "בו", "איפוך"]

abbrev polite (king wicked followsLaqish : Bool) : Bool := if followsLaqish then king else !wicked
abbrev saysKing (reversed speakerIsLaqish : Bool) : Bool := xor reversed speakerIsLaqish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 3 = ["ואמר", "ר\"ל", "מלך"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 4 = ["ורבי", "יוחנן", "אמר", "רשע"]) else
  false

theorem textualCase (k f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["מלך", "הוא", "והסביר", "לו", "פנים"]) ∧
    (polite k true f = true ↔ f = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 4 = ["והעיז", "פניך", "בו", "איפוך"]) ∧
    (saysKing true true = false ∧ saysKing true false = true ∧ saysKing false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KingOrWickedAtTheRiverbank
