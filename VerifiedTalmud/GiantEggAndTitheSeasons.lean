import VerifiedTalmud.Catalog
/-! 57b:5–6. The numbers are those of the tale. Rav Ashi explains that the egg was an unfertilized one that the bird cast out. One season falls before each of Passover, Shavuot and Sukkot. -/
namespace Talmud.GiantEggAndTitheSeasons
open Catalog

def paragraph5 : List String := ["פעם", "אחת", "נפלה", "ביצת", "בר", "יוכני", "וטבעה", "ששים", "כרכים", "ושברה", "שלש", "מאות", "ארזים", "ומי", "שדיא", "ליה", "והא", "כתיב", "(איוב", "לט,", "יג)", "כנף", "רננים", "נעלסה", "אמר", "רב", "אשי", "ההוא", "מוזרתא", "הואי:"]
def paragraph6 : List String := ["מתני׳", "שלש", "גרנות", "למעשר", "בהמה", "בפרס", "הפסח", "ובפרס", "העצרת", "ובפרס", "החג", "והן", "גרנות", "של", "מעשר", "בהמה", "דברי", "ר'", "עקיבא"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 26).take 1 = ["אשי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 48).take 1 = ["עקיבא"]) else
  false

theorem textualCase (c t : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 7 = ["וטבעה", "ששים", "כרכים", "ושברה", "שלש", "מאות", "ארזים"]) ∧
    (c = 60 → t = 300 → t = 5 * c) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p s k : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 4 = ["שלש", "גרנות", "למעשר", "בהמה"]) ∧
    (p = 1 → s = 1 → k = 1 → p + s + k = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GiantEggAndTitheSeasons
