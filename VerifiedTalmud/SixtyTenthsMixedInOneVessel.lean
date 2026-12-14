import VerifiedTalmud.Catalog
/-! 18b:1–2. Sixty tenths of flour can be mixed with oil in one vessel; sixty-one cannot. The definition marks the quantities that are fit for mixing, so that the lack of actual mixing does not disqualify them. Whatever is fit for mixing is not disqualified by the lack of mixing; any quantity up to sixty tenths is fit. -/
namespace Talmud.SixtyTenthsMixedInOneVessel
open Catalog

def paragraph1 : List String := ["והתנן", "ששים", "נבללין", "ששים", "וא'", "אין", "נבללין", "והוינן", "בה", "כי", "אינם", "נבללין", "מאי", "הוי", "והתנן", "לא", "בלל", "כשרה"]
def paragraph2 : List String := ["ואמר", "ר'", "זירא", "כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו", "וכל", "שאינו", "ראוי", "לבילה", "בילה", "מעכבת", "בו"]

def words : List String := paragraph1 ++ paragraph2
abbrev validUnmixed (tenths : Nat) : Bool := tenths ≤ 60

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 20).take 3 = ["זירא", "כל", "הראוי"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 1).take 3 = ["ששים", "נבללין", "ששים"]) ∧
    (validUnmixed 60 = true ∧ validUnmixed 61 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 21).take 7 = ["כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו"]) ∧
    (n ≤ 60 → validUnmixed n = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [validUnmixed, h]

end Talmud.SixtyTenthsMixedInOneVessel
