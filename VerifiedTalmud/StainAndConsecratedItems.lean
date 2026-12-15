import VerifiedTalmud.Catalog
/-! 53b:2–3. View 0 is Rabbi (Yehuda HaNasi), view 1 Rabbi Shimon ben Elazar (written ר"ש בן אלעזר); the flag marks consecrated items as against her own status. On Rabbi’s view both are impure retroactively. He renders consecrated items impure retroactively but not herself, lest her stain be more stringent than her seeing of blood. -/
namespace Talmud.StainAndConsecratedItems
open Catalog

def paragraph2 : List String := ["ת\"ר", "הרואה", "כתם", "מטמאה", "עצמה", "וקדשים", "למפרע", "דברי", "רבי"]
def paragraph3 : List String := ["ר\"ש", "בן", "אלעזר", "אומר", "קדשים", "מטמאה", "עצמה", "אינה", "מטמאה", "שלא", "יהא", "כתמה", "חמור", "מראייתה"]

def words : List String := paragraph2 ++ paragraph3
abbrev retro (view : Nat) (sacred : Bool) : Bool := if view = 0 then true else sacred

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 2 = ["דברי", "רבי"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 9).take 4 = ["ר\"ש", "בן", "אלעזר", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 3).take 4 = ["מטמאה", "עצמה", "וקדשים", "למפרע"]) ∧
    (retro 0 s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 18).take 5 = ["שלא", "יהא", "כתמה", "חמור", "מראייתה"]) ∧
    (retro 1 true = true ∧ retro 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StainAndConsecratedItems
