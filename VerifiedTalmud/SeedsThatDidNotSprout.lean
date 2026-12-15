import VerifiedTalmud.Catalog
/-! 92a:1. The first flag marks inedible garden seeds, bought only for sowing, the second Rabban Shimon ben Gamliel’s view. The first tanna exempts the seller, even for flaxseed. Rabban Shimon ben Gamliel of the Mishnah is taken to be Rabban Shimon ben Gamliel II. For garden seeds that are not eaten, which are bought only to be sown, he is liable. -/
namespace Talmud.SeedsThatDidNotSprout
open Catalog

def words : List String := ["מתני׳", "המוכר", "פירות", "לחברו", "וזרען", "ולא", "צמחו", "ואפילו", "זרע", "פשתן", "אינו", "חייב", "באחריותן", "ר\"ש", "בן", "גמליאל", "אומר", "זרעוני", "גינה", "שאינן", "נאכלין", "חייב", "באחריותן:"]

abbrev sellerLiable (inedibleGardenSeeds followsRSBG : Bool) : Bool := inedibleGardenSeeds && followsRSBG

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 13).take 4 = ["ר\"ש", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 6 = ["ואפילו", "זרע", "פשתן", "אינו", "חייב", "באחריותן"]) ∧
    (sellerLiable false r = false ∧ sellerLiable s false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 17).take 5 = ["זרעוני", "גינה", "שאינן", "נאכלין", "חייב"]) ∧
    (sellerLiable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeedsThatDidNotSprout
