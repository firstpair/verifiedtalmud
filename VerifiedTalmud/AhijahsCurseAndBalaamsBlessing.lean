import VerifiedTalmud.Catalog
/-! 20a:13. The flags mark whether each speaker is a friend. “Faithful are the wounds of a friend, but the kisses of an enemy are profuse”: a friend’s curse is worth more than an enemy’s blessing. Only when it comes from a friend and the other from an enemy. -/
namespace Talmud.AhijahsCurseAndBalaamsBlessing
open Catalog

def words : List String := ["(מלכים", "א", "יד,", "טו)", "והכה", "ה'", "את", "ישראל", "כאשר", "ינוד", "הקנה", "במים", "אמר", "רב", "יהודה", "אמר", "רב", "לברכה", "דאמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "מאי", "דכתיב", "(משלי", "כז,", "ו)", "נאמנים", "פצעי", "אוהב", "ונעתרות", "נשיקות", "שונא", "טובה", "קללה", "שקילל", "אחיה", "השילוני", "את", "ישראל", "יותר", "מברכה", "שבירכן", "בלעם", "הרשע"]

abbrev better (firstFromFriend secondFromFriend : Bool) : Bool := firstFromFriend && !secondFromFriend

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 13).take 1 = ["רב"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 20).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 25).take 1 = ["יונתן"]) else
  if p = «ahijah-the-shilonite» then decide ((words.drop 40).take 2 = ["אחיה", "השילוני"]) else
  if p = «balaam» then decide ((words.drop 47).take 1 = ["בלעם"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «ahijah-the-shilonite» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 37).take 5 = ["טובה", "קללה", "שקילל", "אחיה", "השילוני"]) ∧
    (better true false = true ∧ better false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «ahijah-the-shilonite» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 31).take 6 = ["נאמנים", "פצעי", "אוהב", "ונעתרות", "נשיקות", "שונא"]) ∧
    (better a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AhijahsCurseAndBalaamsBlessing
