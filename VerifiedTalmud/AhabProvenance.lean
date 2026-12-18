import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5a:3. EXCEPTION Separate the biblical description of food from the attribution to Ahab’s slaughterhouse and from the proposed general inference. -/
namespace Talmud.AhabProvenance
open Catalog

def passage : List String := ["לימא", "מסייע", "ליה", "(מלכים", "א", "יז,", "ו)", "והעורבים", "מביאים", "לו", "לחם", "ובשר", "בבקר", "ולחם", "ובשר", "בערב", "ואמר", "רב", "יהודה", "אמר", "רב", "מבי", "טבחי", "דאחאב", "על", "פי", "הדבור", "שאני"]

def identify (w : String) : Option Person :=
  if w = "דאחאב" then some «ahab» else if w = "רב" then some «rav» else none

def attribution3 : List String := ["לימא", "מסייע", "ליה", "(מלכים", "א", "יז,", "ו)", "והעורבים", "מביאים", "לו", "לחם", "ובשר", "בבקר", "ולחם", "ובשר", "בערב", "ואמר", "רב", "יהודה", "אמר", "רב", "מבי", "טבחי", "דאחאב", "על", "פי", "הדבור", "שאני"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution3.drop 17).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution3.drop 19).take 2 = ["אמר", "רב"]) else
  if p = «ahab» then decide ((attribution3.drop 23).take 1 = ["דאחאב"]) else
  false

theorem attribution :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «ahab» = true) ∧
    ((passage.take 16).filterMap identify = [] ∧
    ((passage.drop 20).take 4).filterMap identify = [«rav»,«ahab»]) := by
  refine ⟨by decide, ?_⟩
  decide

def permitted (eater provider : Person) (usual command : Prop) :=
  usual ∨ (eater = «elijah» ∧ provider = «ahab» ∧ command)

theorem exceptional : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «ahab» = true) ∧
    (¬ (∀ ordinary command : Prop,
    permitted «elijah» «ahab» ordinary command → ordinary)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact h False True (by simp [permitted])

theorem withoutCommand (ordinary : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «ahab» = true) ∧
    (permitted «elijah» «ahab» ordinary False ↔ ordinary) := by
  refine ⟨by decide, ?_⟩
  simp [permitted]

end Talmud.AhabProvenance
