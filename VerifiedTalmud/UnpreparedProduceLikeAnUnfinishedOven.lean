import VerifiedTalmud.Catalog
/-! 118a:22–23. Kind 0 is food, 1 a vessel such as an oven, 2 a carcass; the flag marks food rendered susceptible or a vessel finished. Unprepared produce is like an unfinished oven: neither is yet susceptible, so the leniency is not unique to food. Carcasses and vessels transmit impurity without contact, as a carcass by carrying and an oven through its airspace; food transmits it only by contact. -/
namespace Talmud.UnpreparedProduceLikeAnUnfinishedOven
open Catalog

def paragraph22 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "פירות", "שלא", "הוכשרו", "כתנור", "שלא", "נגמרה", "מלאכתו", "דמי"]
def paragraph23 : List String := ["אלא", "פריך", "הכי", "מה", "להנך", "שכן", "מטמאין", "שלא", "בנגיעה", "תאמר", "בזרעים", "שאין", "מטמאין", "אלא", "בנגיעה"]

def words : List String := paragraph22 ++ paragraph23
abbrev susceptible (complete : Bool) (kind : Nat) : Bool := complete && decide (kind ≤ 2)
abbrev defilesBy (kind : Nat) (contact : Bool) : Bool := contact || decide (kind ≠ 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 0).take 6 = ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 6).take 8 = ["פירות", "שלא", "הוכשרו", "כתנור", "שלא", "נגמרה", "מלאכתו", "דמי"]) ∧
    (susceptible false 0 = susceptible false 1 ∧ susceptible false 0 = false ∧ susceptible true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 19).take 4 = ["שכן", "מטמאין", "שלא", "בנגיעה"]) ∧
    (defilesBy 1 false = true ∧ defilesBy 2 false = true ∧ defilesBy 0 false = false ∧ defilesBy 0 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnpreparedProduceLikeAnUnfinishedOven
