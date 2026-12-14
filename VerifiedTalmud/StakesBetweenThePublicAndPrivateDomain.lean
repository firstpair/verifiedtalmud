import VerifiedTalmud.Catalog
/-! 37b:14. The flag marks the public domain. A doubt of impurity is pure in the public domain and impure in the private domain, so the stakes showed where each began. Rabbi Yehuda is the Tanna of the baraita. Those in doubt in the private domain were impure, so Rabbi Yannai sent them to immerse in the water of the river pit. -/
namespace Talmud.StakesBetweenThePublicAndPrivateDomain
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "ר'", "יהודה", "אומר", "קורות", "נעץ", "להם", "ואמר", "עד", "כאן", "רשות", "הרבים", "עד", "כאן", "רשות", "היחיד", "כי", "אתו", "לקמיה", "דרבי", "ינאי", "אמר", "להו", "הא", "מיא", "בשיקעתא", "דבנהרא", "זילו", "טבולו:"]

abbrev impureInDoubt (publicDomain : Bool) : Bool := !publicDomain
abbrev mustImmerse (privateDomainDoubt : Bool) : Bool := privateDomainDoubt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yannai» then decide ((words.drop 21).take 2 = ["דרבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 10).take 8 = ["עד", "כאן", "רשות", "הרבים", "עד", "כאן", "רשות", "היחיד"]) ∧
    (impureInDoubt true = false ∧ impureInDoubt false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 25).take 5 = ["הא", "מיא", "בשיקעתא", "דבנהרא", "זילו"]) ∧
    (mustImmerse (impureInDoubt false) = true ∧ mustImmerse (impureInDoubt true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StakesBetweenThePublicAndPrivateDomain
