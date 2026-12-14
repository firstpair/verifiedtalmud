import VerifiedTalmud.Catalog
/-! 40a:6–8. The flags mark a caesarean birth and the extra word “she gives birth” including it. Reish Lakish gives the derivation; his name is abbreviated in the Hebrew, so he is not linked. The flags mark falling under “for a son” and under “for a daughter.” Bar Livai reads each “in any case,” so an offspring of uncertain sex falls under one of them. Bar Livai is not linked: the catalog has Rabbah bar Livai and Rabbi Livai, and neither is clearly he. -/
namespace Talmud.BirthByCaesarean
open Catalog

def paragraph6 : List String := ["ור\"ש", "מאי", "טעמיה", "אמר", "ר\"ל", "אמר", "קרא", "תלד", "לרבות", "יוצא", "דופן"]
def paragraph7 : List String := ["ורבנן", "האי", "מבעי", "ליה", "לרבות", "טומטום", "ואנדרוגינוס", "דסלקא", "דעתך", "אמינא", "זכר", "ונקבה", "כתיב", "זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס", "קמ\"ל"]
def paragraph8 : List String := ["ורבי", "שמעון", "נפקא", "ליה", "מדתני", "בר", "ליואי", "דתני", "בר", "ליואי", "לבן", "לבן", "מכל", "מקום", "לבת", "לבת", "מ\"מ"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev birthLaws (caesarean includedByVerse : Bool) : Bool := !caesarean || includedByVerse
abbrev covered (son daughter : Bool) : Bool := son || daughter

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 32).take 4 = ["ורבי", "שמעון", "נפקא", "ליה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 4 = ["תלד", "לרבות", "יוצא", "דופן"]) ∧
    (birthLaws true i = i ∧ birthLaws false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 6 = ["לבן", "לבן", "מכל", "מקום", "לבת", "לבת"]) ∧
    (covered s d = true ↔ s = true ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.BirthByCaesarean
