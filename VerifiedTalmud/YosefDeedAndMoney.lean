import VerifiedTalmud.Catalog
/-! 41b:11–12. The flags record whether the ruling attributed to Rabbi applies with a deed and with money. Rav Yosef says the same dispute extends to money. A true flag marks the permissive position. The reply explains why the dispute is not phrased so as to show the strength of the Rabbis. -/
namespace Talmud.YosefDeedAndMoney
open Catalog

def paragraph11 : List String := ["אמר", "לך", "רב", "יוסף", "פליגי", "בשטר", "וה\"ה", "בכסף", "והא", "דקא", "מיפלגי", "בשטר", "להודיעך", "כחו", "דרבי"]
def paragraph12 : List String := ["וליפלגי", "בכסף", "ולהודיעך", "כחן", "דרבנן", "כח", "דהיתירא", "עדיף", "ליה"]

def words : List String := paragraph11 ++ paragraph12
abbrev consistent (deed money : Bool) := !deed || money
abbrev shown (lenient : Bool) := lenient

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 1 = ["יוסף"]) else
  if p = «rabi» then decide ((words.drop 14).take 1 = ["דרבי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 8).take 7 = ["והא", "דקא", "מיפלגי", "בשטר", "להודיעך", "כחו", "דרבי"]) ∧
    (consistent true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 20).take 4 = ["כח", "דהיתירא", "עדיף", "ליה"]) ∧
    (shown a ≠ shown b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YosefDeedAndMoney
