import VerifiedTalmud.Catalog
/-! 129a:1–2. The first flag says the view was already refuted, the second that the halakha is already known not to follow it. Mar bar Rav Ashi is not the halakha; Shmuel, Rav Sheshet and Rav Pappa were refuted; neither needs excluding. Rava adds rather than conflicts. Only a view neither refuted nor already rejected as halakha needs exclusion: the view of Rabbi Yoḥanan. -/
namespace Talmud.MarZutraExcludesRabbiYochanan
open Catalog

def paragraph1 : List String := ["אי", "לאפוקי", "מדרבא", "מוסיף", "הוא", "אי", "דמר", "בר", "רב", "אשי", "לית", "הלכתא", "כמר", "בר", "רב", "אשי", "אי", "לאפוקי", "מדשמואל", "ורב", "ששת", "ורב", "פפא", "הא", "איתותבו"]
def paragraph2 : List String := ["אלא", "לאפוקי", "מדרבי", "יוחנן", "ומאתקפתא", "דמר", "בר", "רב", "אשי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsExclusion (alreadyRefuted notHalakha : Bool) : Bool := !alreadyRefuted && !notHalakha

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["מדרבא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 6).take 4 = ["דמר", "בר", "רב", "אשי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 1 = ["מדשמואל"]) else
  if p = «rav-sheshet» then decide ((words.drop 19).take 2 = ["ורב", "ששת"]) else
  if p = «rav-pappa» then decide ((words.drop 21).take 2 = ["ורב", "פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 2 = ["מדרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 15 = ["לית", "הלכתא", "כמר", "בר", "רב", "אשי", "אי", "לאפוקי", "מדשמואל", "ורב", "ששת", "ורב", "פפא", "הא", "איתותבו"]) ∧
    (needsExclusion false true = false ∧ needsExclusion true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 4 = ["אלא", "לאפוקי", "מדרבי", "יוחנן"]) ∧
    (needsExclusion a b = true ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MarZutraExcludesRabbiYochanan
