import VerifiedTalmud.Catalog
/-! 69a:13–15. The first flag marks the morning declaration of Rabbi Yehuda. The second marks produce gleaned after the declaration. An evening declaration speaks of what was already gleaned. -/
namespace Talmud.MorningOrEveningDeclaration
open Catalog

def paragraph13 : List String := ["ומי", "א\"ר", "יוחנן", "הכי", "והא\"ר", "יוחנן", "צנועין", "ורבי", "דוסא", "אמרו", "דבר", "אחד", "ורבי", "דוסא", "נלקט", "קאמר"]
def paragraph14 : List String := ["דתניא", "רבי", "יהודה", "אומר", "שחרית", "בעל", "הבית", "עומד", "ואומר", "כל", "שילקטו", "עניים", "היום", "יהא", "הפקר"]
def paragraph15 : List String := ["רבי", "דוסא", "אומר", "לעיתותי", "ערב", "אומר", "כל", "שלקטו", "עניים", "יהא", "הפקר"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev covered (morning gleanedLater : Bool) := morning || !gleanedLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["יוחנן", "צנועין"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 4 = ["דתניא", "רבי", "יהודה", "אומר"]) else
  if p = «rabbi-dosa» then decide ((words.drop 31).take 3 = ["רבי", "דוסא", "אומר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 20).take 11 = ["שחרית", "בעל", "הבית", "עומד", "ואומר", "כל", "שילקטו", "עניים", "היום", "יהא", "הפקר"]) ∧
    (covered true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 34).take 8 = ["לעיתותי", "ערב", "אומר", "כל", "שלקטו", "עניים", "יהא", "הפקר"]) ∧
    (covered false g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MorningOrEveningDeclaration
