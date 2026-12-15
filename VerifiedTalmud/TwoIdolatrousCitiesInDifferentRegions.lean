import VerifiedTalmud.Catalog
/-! 16b:16–17. Numbers count cities in Judea and in the Galilee; one in each is allowed, two in one region or three are not. The baraita follows Rabbi Shimon (bar Yoḥai), who expounds the reason of the verse: gentiles might hear and invade. The flag says the city is near the frontier. -/
namespace Talmud.TwoIdolatrousCitiesInDifferentRegions
open Catalog

def paragraph16 : List String := ["תניא", "כוותיה", "דר\"י", "אין", "עושין", "שלש", "עיירות", "מנודחות", "בארץ", "ישראל", "אבל", "עושין", "אותם", "שתים", "כגון", "אחת", "ביהודה", "ואחת", "בגליל", "אבל", "שתים", "ביהודה", "ושתים", "בגליל", "אין", "עושין", "וסמוכה", "לספר", "אפילו", "אחת", "אין", "עושין", "מאי", "טעמא", "שמא", "ישמעו", "נכרים", "ויחריבו", "את", "ארץ", "ישראל"]
def paragraph17 : List String := ["ותיפוק", "לי", "דמקרבך", "אמר", "רחמנא", "ולא", "מן", "הספר", "רבי", "שמעון", "היא", "דדריש", "טעמא", "דקרא:"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayDesignate (judea galilee : Nat) (nearFrontier : Bool) : Bool := !nearFrontier && judea ≤ 1 && galilee ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 49).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 9 = ["אבל", "עושין", "אותם", "שתים", "כגון", "אחת", "ביהודה", "ואחת", "בגליל"]) ∧
    (mayDesignate 1 1 false = true ∧ mayDesignate 2 0 false = false ∧ mayDesignate 0 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 49).take 5 = ["רבי", "שמעון", "היא", "דדריש", "טעמא"]) ∧
    (mayDesignate 1 0 a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoIdolatrousCitiesInDifferentRegions
