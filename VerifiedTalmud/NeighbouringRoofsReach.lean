import VerifiedTalmud.Catalog
/-! 70b:9–11. The first flag records that the neighbour’s hand can reach. A false second flag selects the teaching that conditions the permission on being out of reach. The second baraita, about roofs side by side, is raised as a difficulty for Rav. He answers that the first teaching supports him. -/
namespace Talmud.NeighbouringRoofsReach
open Catalog

def paragraph9 : List String := ["ת\"ש", "רשב\"ג", "אומר", "גגו", "של", "חבר", "למעלה", "מגגו", "של", "ע\"ה", "אותו", "חבר", "שוטח", "שם", "פירות", "ומניח", "שם", "כלים", "ובלבד", "שלא", "תהא", "ידו", "של", "ע\"ה", "מגעת", "לשם", "קשיא", "לרבי", "יוחנן"]
def paragraph10 : List String := ["אמר", "לך", "רבי", "יוחנן", "שאני", "התם", "דאית", "ליה", "לאישתמוטי", "מימר", "אמר", "אימצורי", "קא", "ממצרא"]
def paragraph11 : List String := ["ת\"ש", "גגו", "של", "חבר", "בצד", "גגו", "של", "עם", "הארץ", "אותו", "חבר", "שוטח", "שם", "פירות", "ומניח", "שם", "כלים", "ואע\"פ", "שידו", "של", "עם", "הארץ", "מגעת", "לשם", "קשיא", "לרב", "אמר", "לך", "רב", "לאו", "איכא", "ר\"ש", "בן", "גמליאל", "דקאי", "כוותי", "אנא", "דאמרי", "כר\"ש", "בן", "גמליאל:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev allowed (withinReach lenient : Bool) := !withinReach || lenient

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rav» then decide ((words.drop 67).take 2 = ["קשיא", "לרב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 6 = ["גגו", "של", "חבר", "למעלה", "מגגו", "של"] ∧
     (words.drop 10).take 8 = ["אותו", "חבר", "שוטח", "שם", "פירות", "ומניח", "שם", "כלים"]) ∧
    (allowed r false = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 61).take 6 = ["שידו", "של", "עם", "הארץ", "מגעת", "לשם"] ∧
     (words.drop 67).take 2 = ["קשיא", "לרב"]) ∧
    (allowed true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.NeighbouringRoofsReach
