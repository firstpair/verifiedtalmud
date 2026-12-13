import VerifiedTalmud.Catalog
/-! 123b:12. In the majority-torn garment described here, test whether a scarf-sized area remains intact. -/
namespace Talmud.AttachedScarf
open Catalog

def words : List String := ["אמר", "רב", "הונא", "משום", "ר\"ש", "בר'", "יוסי", "לא", "שנו", "אלא", "שלא", "שייר", "בה", "כדי", "מעפורת", "אבל", "שייר", "בה", "כדי", "מעפורת", "חבור"]

def named (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false
def attached (scarfRemains : Bool) := scarfRemains

theorem contrast :
    named «rav-huna» = true ∧
    (words.drop 10).take 5 = ["שלא", "שייר", "בה", "כדי", "מעפורת"] ∧
    (words.drop 15).take 6 = ["אבל", "שייר", "בה", "כדי", "מעפורת", "חבור"] ∧
    (attached true = true ∧ attached false = false) := by
  decide

theorem counterexample :
    named «rav-huna» = true ∧
    (words.drop 7).take 3 = ["לא", "שנו", "אלא"] ∧
    (words.drop 16).take 5 = ["שייר", "בה", "כדי", "מעפורת", "חבור"] ∧
    (¬ (∀ r : Bool, attached r = false)) := by
  decide

end Talmud.AttachedScarf
