import VerifiedTalmud.Catalog
/-! 43b:12–14. The first flag marks death caused by an ox, the second an intentional goring. Where unintended, the owner pays the value of the dead; Rava asks whether fire is the same. The first flag marks the dilemma, the second an answer. It is not known, and it stands unresolved. -/
namespace Talmud.UnintendedFireTeiku
open Catalog

def paragraph12 : List String := ["אלא", "רבא", "גופיה", "אבעויי", "מבעיא", "ליה", "אשו", "שלא", "בכוונה", "מי", "משלם", "דמים", "או", "לא"]
def paragraph13 : List String := ["מי", "אמרינן", "גבי", "שור", "הוא", "דבכוונה", "משלם", "כופר", "שלא", "בכוונה", "משלם", "דמים", "אבל", "אשו", "דבכוונה", "לא", "משלם", "כופר", "שלא", "בכוונה", "נמי", "לא", "משלם", "דמים", "או", "דלמא", "כיון", "דגבי", "שורו", "שלא", "בכוונה", "אע\"ג", "דליכא", "כופר", "משלם", "דמים", "גבי", "אשו", "נמי", "אע\"ג", "דבכוונה", "לא", "משלם", "כופר", "שלא", "בכוונה", "מיהת", "משלם", "דמים"]
def paragraph14 : List String := ["ולא", "ידעינן", "תיקו:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev paysValueForOx (ox intentional : Bool) : Bool := ox && !intentional
abbrev settled (dilemma resolved : Bool) : Bool := dilemma && resolved

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 16).take 10 = ["גבי", "שור", "הוא", "דבכוונה", "משלם", "כופר", "שלא", "בכוונה", "משלם", "דמים"]) ∧
    (paysValueForOx true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 63).take 2 = ["ולא", "ידעינן"]) ∧
    (settled true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnintendedFireTeiku
