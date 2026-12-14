import VerifiedTalmud.Catalog
/-! 40b:12–13. The flags mark sky-blue fringes, wool and linen. Without the sky-blue fringes wool and linen together are forbidden; the sky-blue threads carry no prohibition of diverse kinds. A cloak in which a child covers his head and most of his body already requires fringes; one that covers less is not a cloak for this purpose. -/
namespace Talmud.SkyBlueThreadsAndDiverseKinds
open Catalog

def paragraph12 : List String := ["אמר", "ר'", "זירא", "אמר", "רב", "מתנא", "אמר", "שמואל", "תכלת", "אין", "בה", "משום", "כלאים", "ואפי'", "בטלית", "פטורה"]
def paragraph13 : List String := ["מאי", "טלית", "פטורה", "אילימא", "דלית", "בה", "שיעורא", "והתניא", "טלית", "שהקטן", "מתכסה", "בו", "ראשו", "ורובו"]

def words : List String := paragraph12 ++ paragraph13
abbrev permittedMix (skyBlue wool linen : Bool) := !(wool && linen) || skyBlue
abbrev needsFringes (coversHead coversMost : Bool) := coversHead && coversMost

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rav-matenah» then decide ((words.drop 4).take 2 = ["רב", "מתנא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  false

theorem textualCase (w l : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 5 = ["תכלת", "אין", "בה", "משום", "כלאים"]) ∧
    (permittedMix true w l = true ∧ permittedMix false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 6 = ["טלית", "שהקטן", "מתכסה", "בו", "ראשו", "ורובו"]) ∧
    (needsFringes true true = true ∧ needsFringes h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SkyBlueThreadsAndDiverseKinds
