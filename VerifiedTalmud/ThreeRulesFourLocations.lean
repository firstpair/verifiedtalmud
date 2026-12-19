import VerifiedTalmud.Catalog
/-! 14a:27–28. The objection counts distinct rules. Rav Naḥman bar Yitzḥak’s reply on 14b:1 counts four settings for three rules. Treat a further application of an existing principle as a new setting. Adding one such setting creates an excess of one for any original count. -/
namespace Talmud.ThreeRulesFourLocations
open Catalog

def paragraph27 : List String := ["א\"ה", "ארבעה", "שלשה", "הוו"]
def paragraph28 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק"]

def words : List String := paragraph27 ++ paragraph28
def context14bp1 : List String := ["שלשה", "כללות", "בארבע", "מקומות"]
def excessCases (places principles : Nat) := places - principles

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 5).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 1).take 3 = ["ארבעה", "שלשה", "הוו"]) ∧
    ((context14bp1.drop 0).take 4 = ["שלשה", "כללות", "בארבע", "מקומות"] ∧ (excessCases 4 3 = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 4).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) ∧
    ((context14bp1.drop 0).take 4 = ["שלשה", "כללות", "בארבע", "מקומות"] ∧ (excessCases (n+1) n = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold excessCases
  omega

end Talmud.ThreeRulesFourLocations
