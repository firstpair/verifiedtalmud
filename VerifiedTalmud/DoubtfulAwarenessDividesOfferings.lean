import VerifiedTalmud.Catalog
/-! 18b:4. The input says whether doubtful awareness divides, and counts the lapses. Rabbi taught that awareness of a doubt separates sins, so two lapses bring two sin-offerings. With dividing awareness every lapse brings its own sin-offering. -/
namespace Talmud.DoubtfulAwarenessDividesOfferings
open Catalog

def words : List String := ["אמר", "ר'", "זירא", "כאן", "שנה", "רבי", "ידיעות", "ספק", "מחלקות", "לחטאות"]

abbrev sinOfferings (doubtDivides : Bool) (lapses : Nat) : Nat := if doubtDivides then lapses else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "זירא"]) else
  if p = «rabi» then decide ((words.drop 4).take 2 = ["שנה", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 4 = ["ידיעות", "ספק", "מחלקות", "לחטאות"]) ∧
    (sinOfferings true 2 = 2 ∧ sinOfferings false 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 3).take 3 = ["כאן", "שנה", "רבי"]) ∧
    (sinOfferings true (n + 1) = n + 1) := by
  refine ⟨by decide, ?_⟩
  simp [sinOfferings]

end Talmud.DoubtfulAwarenessDividesOfferings
