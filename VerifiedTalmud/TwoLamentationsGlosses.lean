import VerifiedTalmud.Catalog
/-! 16b:7–8. Filter the two glosses by their position relative to the later verse. Only Rav’s example follows it. Both objects occur after the identification in the first gloss and before the second verse begins. -/
namespace Talmud.TwoLamentationsGlosses
open Catalog

def paragraph7 : List String := ["ואמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "מאי", "דכתיב", "(איכה", "א,", "י)", "ידו", "פרש", "צר", "על", "כל", "מחמדיה", "זה", "עמון", "ומואב", "בשעה", "שנכנסו", "עובדי", "כוכבים", "להיכל", "הכל", "נפנו", "על", "כסף", "וזהב", "והם", "נפנו", "על", "ס\"ת", "אמרו", "זה", "שכתוב", "בו", "(דברים", "כג,", "ד)", "לא", "יבא", "עמוני", "ומואבי", "בקהל", "ה'", "ישרף", "באש"]
def paragraph8 : List String := ["(איכה", "א,", "יז)", "צוה", "ה'", "ליעקב", "סביביו", "צריו", "אמר", "רב", "כגון", "הומניא", "לפום", "נהרא"]

def words : List String := paragraph7 ++ paragraph8
def readings : List (Person × Nat) := [(«rabbi-yonatan», 19), («rav», 61)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 6).take 2 = ["רבי", "יונתן"]) else
  if p = «rav» then decide ((words.drop 59).take 2 = ["אמר", "רב"]) else
  if p = «jacob» then decide ((words.drop 56).take 1 = ["ליעקב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rav» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 19).take 3 = ["זה", "עמון", "ומואב"] ∧
     (words.drop 54).take 3 = ["צוה", "ה'", "ליעקב"] ∧
     (words.drop 61).take 4 = ["כגון", "הומניא", "לפום", "נהרא"]) ∧
    ((readings.filter fun x => x.2 > 56).map Prod.fst = [«rav»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rav» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 27).take 5 = ["הכל", "נפנו", "על", "כסף", "וזהב"] ∧
     (words.drop 32).take 4 = ["והם", "נפנו", "על", "ס\"ת"] ∧
     (words.drop 59).take 2 = ["אמר", "רב"]) ∧
    ((readings.filter fun x => x.2 < 30).map Prod.fst = [«rabbi-yonatan»] ∧ 30 < (35 : Nat) ∧ 35 < (54 : Nat)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoLamentationsGlosses
