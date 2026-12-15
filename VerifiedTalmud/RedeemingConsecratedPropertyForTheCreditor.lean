import VerifiedTalmud.Catalog
/-! 23b:8–9. The first flag says the property is consecrated, the second that it has been redeemed. Neither the wife nor the creditor collects from the consecrated property itself. Rabbi Abbahu says it is so that people will not say consecrated property goes out without redemption. -/
namespace Talmud.RedeemingConsecratedPropertyForTheCreditor
open Catalog

def paragraph8 : List String := ["מתני׳", "המקדיש", "נכסיו", "והיתה", "עליו", "כתובת", "אשה", "ובעל", "חוב", "אין", "האשה", "יכולה", "לגבות", "כתובתה", "מן", "ההקדש", "ולא", "ב\"ח", "את", "חובו", "אלא", "הפודה", "פודה", "ע\"מ", "ליתן", "לאשה", "בכתובתה", "ולבעל", "חוב", "את", "חובו", "הקדיש", "תשעים", "מנה", "והיה", "חובו", "מאה", "מנה", "מוסיף", "עוד", "דינר", "ופודה", "את", "הנכסים", "האלו", "על", "מנת", "ליתן", "לאשה", "כתובתה", "ולבעל", "חוב", "את", "חובו:"]
def paragraph9 : List String := ["גמ׳", "למה", "לי", "למימר", "הפודה", "פודה", "משום", "דר'", "אבהו", "דא\"ר", "אבהו", "שלא", "יאמרו", "הקדש", "יוצא", "בלא", "פדיון"]

def words : List String := paragraph8 ++ paragraph9
abbrev collects (fromConsecrated redeemed : Bool) : Bool := !fromConsecrated || redeemed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 61).take 2 = ["דר'", "אבהו"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 7 = ["אין", "האשה", "יכולה", "לגבות", "כתובתה", "מן", "ההקדש"]) ∧
    (collects true false = false ∧ collects false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 65).take 6 = ["שלא", "יאמרו", "הקדש", "יוצא", "בלא", "פדיון"]) ∧
    (collects true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RedeemingConsecratedPropertyForTheCreditor
