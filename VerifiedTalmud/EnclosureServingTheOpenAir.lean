import VerifiedTalmud.Catalog
/-! 100a:1. Rav Huna son of Rav Yehoshua states the limit for the area beneath the tree at Eruvin 99b:23. Measure area and one beit sea in a common integral unit. Equality stays within the stated limit. Apply the area rule to an enclosure used for guarding the open air. Keep its use unchanged. -/
namespace Talmud.EnclosureServingTheOpenAir
open Catalog

def words : List String := ["משום", "דהוי", "דירה", "שתשמישה", "לאויר", "וכל", "דירה", "שתשמישה", "לאויר", "אין", "מטלטלין", "בה", "יתר", "מבית", "סאתים:"]

def context99bp23 : List String := ["גמ׳", "א\"ר", "הונא", "בריה", "דרב", "יהושע", "אין", "מטלטלין", "בו", "יתר", "מבית", "סאתים", "מ\"ט"]
abbrev exceeds1884 (area unit : Nat) := 2 * unit < area
def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((context99bp23.drop 2).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (a u : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 2).take 3 = ["דירה", "שתשמישה", "לאויר"] ∧
     (words.drop 9).take 6 = ["אין", "מטלטלין", "בה", "יתר", "מבית", "סאתים:"]) ∧
    (exceeds1884 a u ↔ 2*u+1 ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold exceeds1884
  omega

theorem consequence (a b u : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 5).take 10 = ["וכל", "דירה", "שתשמישה", "לאויר", "אין", "מטלטלין", "בה", "יתר", "מבית", "סאתים:"]) ∧
    ((¬ exceeds1884 a u ∧ exceeds1884 (a+b) u) ↔ a ≤ 2*u ∧ 2*u-a < b) := by
  refine ⟨by decide, ?_⟩
  unfold exceeds1884
  omega

end Talmud.EnclosureServingTheOpenAir
