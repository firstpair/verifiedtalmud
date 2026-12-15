import VerifiedTalmud.Catalog
/-! 5a:2–3. The flags mark land and pits, ditches or caves dug in it. Damaged land is not simply “here you are”, so the verse is needed there. The first flag marks the land part of a claim, the second partial admission. He admitted the vessels and denied the land; the land is excluded from the oath. -/
namespace Talmud.LandWithPitsAndVesselsWithLand
open Catalog

def paragraph2 : List String := ["אמר", "לך", "איצטריך", "קרא", "היכא", "דחפר", "בה", "בורות", "שיחין", "ומערות"]
def paragraph3 : List String := ["א\"נ", "היכא", "דטענו", "כלים", "וקרקעות", "והודה", "בכלים", "וכפר", "בקרקעות"]

def words : List String := paragraph2 ++ paragraph3
abbrev needsVerse (land dugPits : Bool) : Bool := land && dugPits
abbrev oathFor (isLand admittedPart : Bool) : Bool := !isLand && admittedPart

theorem textualCase (x : Bool) :
    ((words.drop 4).take 6 = ["היכא", "דחפר", "בה", "בורות", "שיחין", "ומערות"]) ∧
    (needsVerse true true = true ∧ needsVerse true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    ((words.drop 15).take 4 = ["והודה", "בכלים", "וכפר", "בקרקעות"]) ∧
    (oathFor true true = false ∧ oathFor false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.LandWithPitsAndVesselsWithLand
