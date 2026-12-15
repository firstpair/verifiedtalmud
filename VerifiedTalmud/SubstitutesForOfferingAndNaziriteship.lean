import VerifiedTalmud.Catalog
/-! 10a:11. The first number counts substitutes for korban, the second those for naziriteship. Konam, konaḥ and konas are three. Naziḳ, naziaḥ and paziaḥ are three, six with the three for offering. -/
namespace Talmud.SubstitutesForOfferingAndNaziriteship
open Catalog

def words : List String := ["מתני׳", "האומר", "(לחבירו)", "קונם", "קונח", "קונס", "הרי", "אלו", "כינויין", "לקרבן", "חרק", "חרך", "חרף", "הרי", "אלו", "כינויין", "לחרם", "נזיק", "נזיח", "פזיח", "הרי", "אלו", "כינויין", "לנזירות", "שבותה", "שקוקה", "נודר", "במוהי", "הרי", "אלו", "כינויין", "לשבועה:"]

abbrev substitutes (forOffering forNazirite : Nat) : Nat := forOffering + forNazirite

theorem textualCase (k : Nat) :
    ((words.drop 3).take 7 = ["קונם", "קונח", "קונס", "הרי", "אלו", "כינויין", "לקרבן"]) ∧
    (substitutes 3 k = 3 + k) := by
  refine ⟨by decide, ?_⟩
  unfold substitutes
  omega

theorem consequence (o : Nat) :
    ((words.drop 17).take 7 = ["נזיק", "נזיח", "פזיח", "הרי", "אלו", "כינויין", "לנזירות"]) ∧
    (substitutes 3 3 = 6 ∧ substitutes o 3 = o + 3) := by
  refine ⟨by decide, ?_⟩
  unfold substitutes
  omega

end Talmud.SubstitutesForOfferingAndNaziriteship
