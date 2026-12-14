import VerifiedTalmud.Catalog
/-! 6b:5–8. The lambs of Shavuot are peace offerings and do not atone. For defilement that occurred between the two. -/
namespace Talmud.GoatsOfShavuot
open Catalog

def paragraph5 : List String := ["ת\"ש", "ר'", "שמעון", "אומר", "כבשי", "עצרת", "למה", "הן", "באין"]
def paragraph6 : List String := ["כבשי", "עצרת", "שלמים", "נינהו", "אלא", "שעירי", "עצרת", "למה", "הן", "באין"]
def paragraph7 : List String := ["על", "טומאת", "מקדש", "וקדשיו"]
def paragraph8 : List String := ["נזרק", "דמו", "של", "ראשון", "שני", "למה", "קרב", "על", "טומאה", "שאורעה", "בין", "זה", "לזה", "אמור", "מעתה", "ראויין", "היו", "ישראל", "להקריב", "קרבנותיהן", "בכל", "עת", "ובכל", "שעה", "אלא", "שחיסך", "הכתוב"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev atones (goat peaceOffering : Bool) := goat && !peaceOffering
abbrev secondNeeded (firstSprinkled defiledSince : Bool) := firstSprinkled && defiledSince

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["שמעון", "אומר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 10 = ["כבשי", "עצרת", "שלמים", "נינהו", "אלא", "שעירי", "עצרת", "למה", "הן", "באין"]) ∧
    (atones g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 6 = ["על", "טומאה", "שאורעה", "בין", "זה", "לזה"]) ∧
    (secondNeeded true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GoatsOfShavuot
