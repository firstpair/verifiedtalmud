import VerifiedTalmud.Catalog
/-! 2a:7. Follow the aligned explanation. The same two polarities are available for a past act and a future one. Doubling the time classes adds exactly one set of polarities. Compare the shared two-to-four wording for oaths and awareness with the repeated count for those inside and outside on Shabbat. Count entries only, without identifying the cases across topics. -/
namespace Talmud.TwoExpandedToFour
open Catalog

def words : List String := ["גמ׳", "תנן", "התם", "שבועות", "שתים", "שהן", "ארבע"]
def context2ap1 : List String := ["מתני׳", "יציאות", "השבת", "שתים", "שהן", "ארבע", "בפנים", "ושתים", "שהן", "ארבע", "בחוץ"]
def context2bp1 : List String := ["ידיעות", "הטומאה", "שתים", "שהן", "ארבע"]


def pairCount (polarities times : Nat) := polarities * times

theorem addingPast (p : Nat) :
    ((context2ap1.drop 3).take 8 = ["שתים", "שהן", "ארבע", "בפנים", "ושתים", "שהן", "ארבע", "בחוץ"] ∧
     (words.drop 1).take 6 = ["תנן", "התם", "שבועות", "שתים", "שהן", "ארבע"]) ∧
    (pairCount p 2 - pairCount p 1 = p ∧ pairCount 2 2 = 4) := by
  refine ⟨by decide, ?_⟩
  unfold pairCount
  omega

theorem repeatedPattern (n : Nat) :
    ((context2ap1.drop 3).take 8 = ["שתים", "שהן", "ארבע", "בפנים", "ושתים", "שהן", "ארבע", "בחוץ"] ∧
     (context2bp1.drop 0).take 5 = ["ידיעות", "הטומאה", "שתים", "שהן", "ארבע"] ∧
     (words.drop 3).take 4 = ["שבועות", "שתים", "שהן", "ארבע"]) ∧
    (2*(2*n) - 2*n = 2*n ∧ (2*(2*n) = 8 ↔ n = 2)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoExpandedToFour
