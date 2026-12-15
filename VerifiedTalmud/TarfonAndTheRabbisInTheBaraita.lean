import VerifiedTalmud.Catalog
/-! 14a:21–23. m is 1 for a forewarned ox and 0 for an innocuous one; d is the damage. The innocuous ox pays half and the forewarned ox pays in full. t is 1 for Rabbi Tarfon’s view. In the injured party’s courtyard the Rabbis charge half for unusual goring by an innocuous ox, so the latter clause follows them; Rabbi Tarfon would charge in full. -/
namespace Talmud.TarfonAndTheRabbisInTheBaraita
open Catalog

def paragraph21 : List String := ["אלא", "פשיטא", "לא", "לזה", "ולא", "לזה", "אלא", "דחד", "וקתני", "סיפא", "תם", "משלם", "חצי", "נזק", "ומועד", "משלם", "נזק", "שלם"]
def paragraph22 : List String := ["אתאן", "לרבנן", "דאמרי", "משונה", "קרן", "בחצר", "הניזק", "חצי", "נזק", "הוא", "דמשלם"]
def paragraph23 : List String := ["רישא", "רבי", "טרפון", "וסיפא", "רבנן"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev pay (muad d : Nat) : Nat := if muad = 1 then d else d / 2
abbrev courtyardHorn (tarfon d : Nat) : Nat := if tarfon = 1 then d else d / 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 30).take 2 = ["רבי", "טרפון"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 10).take 8 = ["תם", "משלם", "חצי", "נזק", "ומועד", "משלם", "נזק", "שלם"]) ∧
    (pay 1 d = d ∧ pay 0 d * 2 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold pay
  simp
  omega

theorem consequence (t d : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 29).take 5 = ["רישא", "רבי", "טרפון", "וסיפא", "רבנן"]) ∧
    (t ≠ 1 → courtyardHorn t d * 2 ≤ d) := by
  refine ⟨by decide, ?_⟩
  intro h
  unfold courtyardHorn
  simp [h]
  omega

end Talmud.TarfonAndTheRabbisInTheBaraita
