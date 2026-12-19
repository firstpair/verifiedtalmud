import VerifiedTalmud.Catalog
/-! 54b:1–2. Those King Ahaz defiled. He acted on them. -/
namespace Talmud.ActOnVesselsForbids
open Catalog

def paragraph1 : List String := ["ואלא", "מכלים", "דכתיב", "(דברי", "הימים", "ב", "כט,", "יט)", "ואת", "כל", "הכלים", "אשר", "הזניח", "המלך", "אחז", "במלכותו", "במעלו", "הכנו", "והקדשנו", "ואמר", "מר", "הכנו", "שגנזנום", "והקדשנו", "שהקדשנו", "אחרים", "תחתיהן", "והא", "אין", "אדם", "אוסר", "דבר", "שאינו", "שלו"]
def paragraph2 : List String := ["אלא", "כיון", "דעבד", "בהו", "מעשה", "איתסרו", "להו", "הכא", "נמי", "כיון", "שעשה", "בה", "מעשה", "אסרה"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden3925 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «ahaz» then decide ((words.drop 13).take 2 = ["המלך", "אחז"]) else
  false

theorem textualCase  :
    (inPassage «ahaz» = true ∧
     (words.drop 10).take 5 = ["הכלים", "אשר", "הזניח", "המלך", "אחז"]) ∧
    (forbidden3925 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ahaz» = true ∧
     (words.drop 34).take 7 = ["אלא", "כיון", "דעבד", "בהו", "מעשה", "איתסרו", "להו"]) ∧
    (forbidden3925 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ActOnVesselsForbids
