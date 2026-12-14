import VerifiedTalmud.Catalog
/-! 23b:7–8. The paragraph quotes only the opening of the verse. The full verse has “bowed” three times, “fell” three times and “lay” once. The flags record a good that comes from the wicked and a righteous recipient. -/
namespace Talmud.SevenActsAndNoBenefit
open Catalog

def paragraph7 : List String := ["א\"ר", "יוחנן", "שבע", "בעילות", "בעל", "אותו", "רשע", "באותה", "שעה", "שנאמר", "(שופטים", "ה,", "כז)", "בין", "רגליה", "כרע", "נפל", "שכב", "וגו'"]
def paragraph8 : List String := ["והא", "קא", "מתהניא", "מבעילה", "דיליה", "א\"ר", "יוחנן", "כל", "טובתן", "של", "רשעים", "אינה", "אלא", "רעה", "אצל", "צדיקים"]

def words : List String := paragraph7 ++ paragraph8
abbrev harmed (goodOfWicked toRighteous : Bool) := goodOfWicked && toRighteous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (k f l : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["שבע", "בעילות", "בעל", "אותו", "רשע", "באותה", "שעה"]) ∧
    (k = 3 → f = 3 → l = 1 → k + f + l = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 9 = ["כל", "טובתן", "של", "רשעים", "אינה", "אלא", "רעה", "אצל", "צדיקים"]) ∧
    (harmed g r = true ↔ g = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.SevenActsAndNoBenefit
