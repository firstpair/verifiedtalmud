import VerifiedTalmud.Catalog
/-! 105b:20. The flags mark words from a friend and words that in substance sustain. Rabbi Shmuel bar Naḥmani citing Rabbi Yonatan (the Amora): Ahijah the Shilonite’s curse came from a friend and sustains; Balaam’s blessing came from an enemy. The flags mark a reed standing by water and its sustaining roots. A reed shaken in the water still stands by the water that sustains it. -/
namespace Talmud.AhijahsCurseBetterThanBalaamsBlessing
open Catalog

def words : List String := ["א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "מאי", "דכתיב", "(משלי", "כז,", "ו)", "נאמנים", "פצעי", "אוהב", "ונעתרות", "נשיקות", "שונא", "טובה", "קללה", "שקילל", "אחיה", "השילוני", "את", "ישראל", "יותר", "מברכה", "שברכם", "בלעם", "הרשע", "אחיה", "השילוני", "קילל", "את", "ישראל", "בקנה", "שנאמר", "(מלכים", "א", "יד,", "טו)", "והכה", "ה'", "את", "ישראל", "כאשר", "ינוד", "הקנה", "במים", "וגו'", "מה", "קנה", "זה", "עומד", "במקום", "מים", "וגיזעו"]

abbrev betterWord (fromFriend sustaining : Bool) := fromFriend && sustaining
abbrev reedEndures (nearWater rootsMany : Bool) := nearWater && rootsMany

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 0).take 4 = ["א\"ר", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 4).take 2 = ["א\"ר", "יונתן"]) else
  if p = «ahijah-the-shilonite» then decide ((words.drop 20).take 2 = ["אחיה", "השילוני"]) else
  if p = «balaam» then decide ((words.drop 27).take 1 = ["בלעם"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «ahijah-the-shilonite» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 17).take 12 = ["טובה", "קללה", "שקילל", "אחיה", "השילוני", "את", "ישראל", "יותר", "מברכה", "שברכם", "בלעם", "הרשע"]) ∧
    (betterWord true true = true ∧ betterWord false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «ahijah-the-shilonite» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 49).take 6 = ["מה", "קנה", "זה", "עומד", "במקום", "מים"]) ∧
    (reedEndures true true = true ∧ reedEndures false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AhijahsCurseBetterThanBalaamsBlessing
