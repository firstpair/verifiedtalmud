import VerifiedTalmud.Catalog
/-! 74a:1–2. The first flag marks that a disqualified head is mixed among them. The view is attributed to Rabbi Eliezer by abbreviation, so he is not linked. The Gemara answers that the Mishnah follows Ḥanan the Egyptian, for whom a slaughtered offering is not rejected. The first flag selects his view. -/
namespace Talmud.HeadsOfMixedOfferings
open Catalog

def paragraph1 : List String := ["ותנן", "ר\"א", "אומר", "אם", "קרב", "הראש", "של", "אחד", "מהן", "יקרבו", "כל", "הראשים"]
def paragraph2 : List String := ["הוא", "דאמר", "כחנן", "המצרי", "דתניא", "חנן", "המצרי", "אומר", "אפילו", "דם", "בכוס", "מביא", "חבירו", "ומזווג", "לו"]

def words : List String := paragraph1 ++ paragraph2
abbrev allOffered (mixed oneAlreadyOffered : Bool) := !mixed || oneAlreadyOffered
abbrev bringsPartner (hananView bloodInCup otherDied : Bool) := otherDied && (hananView || !bloodInCup)

def inPassage (p : Person) : Bool :=
  if p = «chanan-the-egyptian» then decide ((words.drop 17).take 3 = ["חנן", "המצרי", "אומר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «chanan-the-egyptian» = true ∧
     (words.drop 3).take 9 = ["אם", "קרב", "הראש", "של", "אחד", "מהן", "יקרבו", "כל", "הראשים"]) ∧
    (allOffered true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    (inPassage «chanan-the-egyptian» = true ∧
     (words.drop 20).take 7 = ["אפילו", "דם", "בכוס", "מביא", "חבירו", "ומזווג", "לו"]) ∧
    (bringsPartner true b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HeadsOfMixedOfferings
