import VerifiedTalmud.Catalog
/-! 37b:6–7. Kind 0 is a firstborn, 1 an animal tithe, 2 a Paschal offering; the flag marks a substitute made after Passover. By “passing”–“passing” the tithe follows the firstborn, whose substitute is never offered. “If a lamb” includes a substitute made after Passover, which is offered as a peace offering. -/
namespace Talmud.SubstituteOfThePaschalOffering
open Catalog

def paragraph6 : List String := ["אלא", "לרבי", "ישמעאל", "דמוקי", "ליה", "כוליה", "בבכור", "מעשר", "ופסח", "דלא", "קריבה", "תמורתן", "מנא", "ליה", "מעשר", "גמר", "עברה", "עברה", "מבכור"]
def paragraph7 : List String := ["פסח", "בהדיא", "כתב", "ביה", "כשב", "מה", "ת\"ל", "אם", "כשב", "לרבות", "תמורת", "הפסח", "אחר", "הפסח", "שתקרב", "שלמים", "יכול", "אף", "לפני", "הפסח", "כן", "ת\"ל", "הוא"]

def words : List String := paragraph6 ++ paragraph7
abbrev substituteOffered (kind : Nat) (afterPesach : Bool) : Bool := decide (kind = 2) && afterPesach

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["לרבי", "ישמעאל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 5 = ["מעשר", "גמר", "עברה", "עברה", "מבכור"]) ∧
    (substituteOffered 1 a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 28).take 7 = ["לרבות", "תמורת", "הפסח", "אחר", "הפסח", "שתקרב", "שלמים"]) ∧
    (substituteOffered 2 a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SubstituteOfThePaschalOffering
