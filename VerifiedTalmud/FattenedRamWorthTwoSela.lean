import VerifiedTalmud.Catalog
/-! 27a:8–9. A guilt offering needs a ram worth two sela, that is eight dinars. The ram was bought for four dinars and fattened to eight, so it is fit. Two sela are eight dinars, the value the ram reached; the Gemara reads this clause too as speaking of a ram that was fattened. -/
namespace Talmud.FattenedRamWorthTwoSela
open Catalog

def paragraph8 : List String := ["ת\"ש", "לקח", "איל", "בסלע", "ופטמו", "והעמידו", "על", "שתים", "כשר", "ש\"מ", "אדם", "מתכפר", "בשבח", "הקדש", "לא", "פטמו", "שאני", "דהא", "חסר", "ליה", "תמניא"]
def paragraph9 : List String := ["ת\"ש", "לקח", "איל", "בסלע", "והרי", "הוא", "בשתים", "כשר", "הכא", "נמי", "כשפטמו"]

def words : List String := paragraph8 ++ paragraph9
abbrev fitForGuilt (dinars : Nat) : Bool := decide (8 ≤ dinars)
abbrev dinarsOf (sela : Nat) : Nat := 4 * sela

theorem textualCase  :
    ((words.drop 1).take 8 = ["לקח", "איל", "בסלע", "ופטמו", "והעמידו", "על", "שתים", "כשר"]) ∧
    (fitForGuilt (dinarsOf 1) = false ∧ fitForGuilt (dinarsOf 2) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Nat) :
    ((words.drop 22).take 7 = ["לקח", "איל", "בסלע", "והרי", "הוא", "בשתים", "כשר"]) ∧
    (s = 2 → dinarsOf s = 8) := by
  refine ⟨by decide, ?_⟩
  unfold dinarsOf
  omega

end Talmud.FattenedRamWorthTwoSela
