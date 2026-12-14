import VerifiedTalmud.Catalog
/-! 51b:12–13. Modes: 0 burning, 1 stoning, 2 strangulation. A betrothed young woman’s paramour is stoned while she is burned; the conspiring witnesses receive the paramour’s death. Rabbi Yishmael reads “to his brother” and not “to his sister”: their punishment follows the man, not her burning. -/
namespace Talmud.WitnessesWhoConspiredAgainstThePriestsDaughter
open Catalog

def paragraph12 : List String := ["בועלה", "מאי", "כאשר", "זמם", "איכא", "אלא", "זוממיה", "בכלל", "מיתת", "בועלה"]
def paragraph13 : List String := ["משום", "שנאמר", "ועשיתם", "לו", "כאשר", "זמם", "לעשות", "לאחיו", "ולא", "לאחותו", "דברי", "רבי", "ישמעאל"]

def words : List String := paragraph12 ++ paragraph13
abbrev witnessesDeath (paramourDeath herDeath : Nat) : Nat := if paramourDeath = herDeath then herDeath else paramourDeath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 21).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 4 = ["זוממיה", "בכלל", "מיתת", "בועלה"]) ∧
    (witnessesDeath 1 0 = 1 ∧ witnessesDeath 2 0 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 16).take 4 = ["לעשות", "לאחיו", "ולא", "לאחותו"]) ∧
    (witnessesDeath 1 0 ≠ 0 ∧ witnessesDeath 2 0 ≠ 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesWhoConspiredAgainstThePriestsDaughter
