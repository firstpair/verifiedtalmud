import VerifiedTalmud.Catalog
/-! 8a:13–14. His afflictions atone for the seven causes; the offering only permits him to enter the congregation. Rav Hoshaya reads “for all their sins” to exclude what is brought for impurity alone. -/
namespace Talmud.NazirOfferingNotForSin
open Catalog

def paragraph13 : List String := ["ולר'", "שמואל", "בר", "נחמני", "דאמר", "על", "שבעה", "דברים", "נגעים", "באין", "מאי", "איכא", "למימר", "התם", "נגעיה", "דאכפר", "ליה", "וקרבן", "לאישתרויי", "בקהל"]
def paragraph14 : List String := ["ואימא", "נזיר", "טמא", "דחלק", "דמייתי", "תורים", "ובני", "יונה", "אמר", "רב", "הושעיא", "לכל", "חטאתם", "ולא", "לכל", "טומאתם"]

def words : List String := paragraph13 ++ paragraph14
abbrev atones (forSin permitsEntry : Bool) := forSin
abbrev goatAtones (sin impurityOffering : Bool) := sin && !impurityOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rav-hoshaya» then decide ((words.drop 29).take 2 = ["רב", "הושעיא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 13).take 7 = ["התם", "נגעיה", "דאכפר", "ליה", "וקרבן", "לאישתרויי", "בקהל"]) ∧
    (atones false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 31).take 5 = ["לכל", "חטאתם", "ולא", "לכל", "טומאתם"]) ∧
    (goatAtones s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NazirOfferingNotForSin
