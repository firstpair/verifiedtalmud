import VerifiedTalmud.Catalog
/-! 48a:14. Code 1 is the view of Rabbi Eliezer; the abbreviation ר״א is taken as Rabbi Eliezer from the mishna (Pesachim 46a), which spells out his dispute with ben Beteira, and from the English. Rabbi follows him. Rabbi Yitzḥak, a Tanna here, holds with ben Beteira; both are left unnamed, since the catalog entry for Rabbi Yitzḥak gathers the Amora and ben Beteira has more than one entry. -/
namespace Talmud.HalakhaOnHallaDuringPassover
open Catalog

def words : List String := ["תניא", "רבי", "אומר", "הלכה", "כר\"א", "ור'", "יצחק", "אמר", "הלכה", "כבן", "בתירא"]

abbrev follows (p : Person) : Nat := if p = «rabi» then 1 else 0
abbrev viewOf (p : Person) : Nat := if p = «rabbi-eliezer-b-hyrcanus» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["רבי", "אומר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 1 = ["כר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 3 = ["רבי", "אומר", "הלכה"]) ∧
    (follows «rabi» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 4 = ["אמר", "הלכה", "כבן", "בתירא"]) ∧
    (follows «rabi» = viewOf «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaOnHallaDuringPassover
