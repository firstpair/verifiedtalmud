import VerifiedTalmud.Catalog
/-! 23b:15. The first flag marks that she is credible to say her husband died, the second that the a fortiori argument is accepted; with both she may bring her own bill of divorce, as Abaye held. ר"ש בן אלעזר is Rabbi Shimon ben Elazar and ר"ע Rabbi Akiva. The women the Sages did not trust to report the husband’s death (first flag false) are still trusted to bring the bill of divorce (second flag); the premise holds whenever they bring it. -/
namespace Talmud.WifeTrustedWithHerGet
open Catalog

def words : List String := ["תניא", "כוותיה", "דאביי", "ר\"ש", "בן", "אלעזר", "אומר", "משום", "ר\"ע", "אשה", "נאמנת", "להביא", "גיטה", "מק\"ו", "ומה", "נשים", "שאמרו", "חכמים", "אין", "נאמנות", "לומר", "מת", "בעלה", "נאמנות", "להביא", "גיטה", "היא", "שנאמנת", "לומר", "מת", "בעלה", "אינו", "דין", "שנאמנת", "להביא", "גיטה"]

abbrev mayBringGet (trustedOnDeath aFortiori : Bool) := trustedOnDeath && aFortiori
abbrev rivalsTrustedWithGet (trustedOnDeath bringsGet : Bool) := !trustedOnDeath && bringsGet

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["כוותיה", "דאביי"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 3).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 7).take 2 = ["משום", "ר\"ע"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 4 = ["אשה", "נאמנת", "להביא", "גיטה"]) ∧
    (mayBringGet true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (g : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 9 = ["ומה", "נשים", "שאמרו", "חכמים", "אין", "נאמנות", "לומר", "מת", "בעלה"]) ∧
    (rivalsTrustedWithGet false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.WifeTrustedWithHerGet
