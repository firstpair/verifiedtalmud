import VerifiedTalmud.Catalog
/-! 5a:3. EXCEPTION Separate the biblical description of food from the attribution to Ahab’s slaughterhouse and from the proposed general inference. -/
namespace Talmud.AhabProvenance
open Catalog

def passage : List String := ["לימא", "מסייע", "ליה", "(מלכים", "א", "יז,", "ו)", "והעורבים", "מביאים", "לו", "לחם", "ובשר", "בבקר", "ולחם", "ובשר", "בערב", "ואמר", "רב", "יהודה", "אמר", "רב", "מבי", "טבחי", "דאחאב", "על", "פי", "הדבור", "שאני"]

def identify (w : String) : Option Person :=
  if w = "דאחאב" then some «ahab» else if w = "רב" then some «rav» else none

theorem attribution :
    (passage.take 16).filterMap identify = [] ∧
    ((passage.drop 20).take 4).filterMap identify = [«rav»,«ahab»] := by decide

def permitted (eater provider : Person) (usual command : Prop) :=
  usual ∨ (eater = «elijah» ∧ provider = «ahab» ∧ command)

theorem exceptional : ¬ (∀ ordinary command : Prop,
    permitted «elijah» «ahab» ordinary command → ordinary) := by
  intro h
  exact h False True (by simp [permitted])

theorem withoutCommand (ordinary : Prop) :
    permitted «elijah» «ahab» ordinary False ↔ ordinary := by simp [permitted]

end Talmud.AhabProvenance
