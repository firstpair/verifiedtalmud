import VerifiedTalmud.Catalog
/-! 94b:8–9. The first flag marks a rule that holds for the sin offering, the second that it holds for every offering. A rule of the sin offering alone would have to be listed. The mishna follows Rabbi Akiva (ר״ע, an unambiguous abbreviation), for whom any blood brought into the Sanctuary to atone is disqualified, so the rule is not special to the sin offering. -/
namespace Talmud.SinOfferingBloodBroughtInside
open Catalog

def paragraph8 : List String := ["זה", "חומר", "בחטאת", "כו':", "ותו", "ליכא", "והאיכא", "שנכנס", "דמה", "(לפני", "ו)", "לפנים", "בחטאות", "החיצונו'"]
def paragraph9 : List String := ["שאם", "נכנס", "דמה", "(לפני", "ו)", "לפנים", "פסולה", "כר\"ע", "דאמר", "כל", "דמים", "שנכנסו", "להיכל", "לכפר", "פסולה"]

def words : List String := paragraph8 ++ paragraph9
abbrev uniqueToSinOffering (appliesToSinOffering appliesToAll : Bool) : Bool := appliesToSinOffering && !appliesToAll
abbrev authority : Person := «rabbi-akiva»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 21).take 1 = ["כר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 5 = ["ותו", "ליכא", "והאיכא", "שנכנס", "דמה"]) ∧
    (uniqueToSinOffering true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 7 = ["דאמר", "כל", "דמים", "שנכנסו", "להיכל", "לכפר", "פסולה"]) ∧
    (authority = «rabbi-akiva» ∧ uniqueToSinOffering true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingBloodBroughtInside
