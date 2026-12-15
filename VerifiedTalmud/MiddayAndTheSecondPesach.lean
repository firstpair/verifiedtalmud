import VerifiedTalmud.Catalog
/-! 98a:5–7. The flags mark that the father died before midday and that the son was registered. A death before midday makes the son an acute mourner from the outset, so he cannot offer it on the first Pesach. The value is the month in which the offering is brought as a Paschal lamb (1 = Nisan, 2 = Iyar, the second Pesach), 0 for a peace-offering. Rava holds the father died before midday: a registered son brings it on the second Pesach; an unregistered son brings a peace-offering. The name Rava is printed in parentheses as an emendation. -/
namespace Talmud.MiddayAndTheSecondPesach
open Catalog

def paragraph5 : List String := ["דמית", "האב", "אימת", "אילימא", "דמית", "קודם", "חצות", "בנו", "ממונה", "עמו", "יביאנו", "לשום", "פסח", "הא", "חלה", "אנינות", "עילויה", "מעיקרא"]
def paragraph6 : List String := ["אלא", "דמית", "אחר", "חצות", "אין", "בנו", "ממונה", "עמו", "יביאנו", "לשום", "שלמים", "הא", "קבעתיה", "חצות"]
def paragraph7 : List String := ["אמר", "(רבא)", "לעולם", "דמית", "קודם", "חצות", "ומאי", "יביאנו", "לשום", "פסח", "לשום", "פסח", "שני"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev firstPesachOK (diedBeforeMidday sonRegistered : Bool) : Bool := sonRegistered && !diedBeforeMidday
abbrev bringsAs (registered beforeMidday : Bool) : Nat := if registered then (if beforeMidday then 2 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 32).take 3 = ["אמר", "(רבא)", "לעולם"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["הא", "חלה", "אנינות", "עילויה", "מעיקרא"]) ∧
    (firstPesachOK true r = false ∧ firstPesachOK false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 40).take 5 = ["לשום", "פסח", "לשום", "פסח", "שני"]) ∧
    (bringsAs true true = 2 ∧ bringsAs false b = 0) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MiddayAndTheSecondPesach
