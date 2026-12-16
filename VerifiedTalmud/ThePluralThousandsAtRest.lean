import VerifiedTalmud.Catalog
/-! 63b:20. The continuation at 64a takes each plural to denote at least two units. Add the two quantities to recover the minimum for the Divine Presence in this teaching. The example on 64a asks about an assembly one short. The boundary calculation isolates that size without asserting that numbers alone suffice. -/
namespace Talmud.ThePluralThousandsAtRest
open Catalog

def words : List String := ["ת\"ר", "(במדבר", "י,", "לו)", "ובנחה", "יאמר", "שובה", "ה'", "רבבות", "אלפי", "ישראל"]

abbrev assembly945 (myriads thousands : Nat) := 10000 * myriads + 1000 * thousands

theorem textualCase (m t : Nat) :
    ((words.drop 6).take 5 = ["שובה", "ה'", "רבבות", "אלפי", "ישראל"]) ∧
    (2 ≤ m → 2 ≤ t → 22000 ≤ assembly945 m t) := by
  refine ⟨by decide, ?_⟩
  unfold assembly945
  omega

theorem consequence (n : Nat) :
    ((words.drop 8).take 3 = ["רבבות", "אלפי", "ישראל"]) ∧
    (n < assembly945 2 2 ∧ assembly945 2 2 ≤ n + 1 ↔ n = 21999) := by
  refine ⟨by decide, ?_⟩
  unfold assembly945
  omega

end Talmud.ThePluralThousandsAtRest
