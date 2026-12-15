import VerifiedTalmud.Catalog
/-! 12a:1. A slave is collected even from the orphans. The first flag is that the debt is collected from the orphans; the second that Rabbi Elazar’s ruling is followed. Plain Rabbi Elazar quoted by Ulla is taken to be the Amora Rabbi Elazar ben Pedat. Ulla evaded him: he stated the full version only once Rav Naḥman was gone. The first flag is that Rav Naḥman is present; the second that the full version is stated. The abbreviation for Rav Naḥman is not taken as a catalog identification. -/
namespace Talmud.UllaReportsRabbiElazarOnOrphans
open Catalog

def words : List String := ["לבתר", "דנפק", "אמר", "להו", "עולא", "הכי", "אמר", "רבי", "אלעזר", "אפי'", "מיתמי", "אמר", "ר\"נ", "אשתמטין", "עולא"]

abbrev collectSlave (fromOrphans elazarView : Bool) : Bool := !fromOrphans || elazarView
abbrev saidOpenly (nachmanPresent fullVersion : Bool) : Bool := fullVersion && !nachmanPresent

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 4).take 1 = ["עולא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["לבתר", "דנפק", "אמר", "להו", "עולא"]) ∧
    (collectSlave true true = true ∧ collectSlave false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (f : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 2 = ["אשתמטין", "עולא"]) ∧
    (saidOpenly false true = true ∧ saidOpenly true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.UllaReportsRabbiElazarOnOrphans
