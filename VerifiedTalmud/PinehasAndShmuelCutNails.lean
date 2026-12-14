import VerifiedTalmud.Catalog
/-! 18a:2–3. The flags mark a mourner and Shmuel’s view that a mourner may cut his nails. Shmuel asked why Pineḥas did not cut them, holding it permitted. When Shmuel mourned he cut his nails and threw them in Pineḥas’s face; on the opposing view a mourner may not cut them. -/
namespace Talmud.PinehasAndShmuelCutNails
open Catalog

def paragraph2 : List String := ["פנחס", "אחוה", "דמר", "שמואל", "איתרע", "ביה", "מילתא", "על", "שמואל", "למישאל", "טעמא", "מיניה", "חזנהו", "לטופרי", "דהוו", "נפישן", "אמר", "ליה", "אמאי", "לא", "שקלת", "להו", "אמר", "ליה", "אי", "בדידיה", "הוה", "מי", "מזלזלת", "ביה", "כולי", "האי"]
def paragraph3 : List String := ["הואי", "(קהלת", "י,", "ה)", "כשגגה", "שיוצא", "מלפני", "השליט", "ואיתרע", "ביה", "מילתא", "בשמואל", "על", "פנחס", "אחוה", "למישאל", "טעמא", "מיניה", "שקלינהו", "לטופריה", "חבטינהו", "לאפיה", "אמר", "ליה", "לית", "לך", "ברית", "כרותה", "לשפתים"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayCut (mourner shmuelsView : Bool) : Bool := !mourner || shmuelsView

def inPassage (p : Person) : Bool :=
  if p = «pinehas-the-brother-of-mar-shmuel» then decide ((words.drop 0).take 4 = ["פנחס", "אחוה", "דמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «pinehas-the-brother-of-mar-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 4 = ["אמאי", "לא", "שקלת", "להו"]) ∧
    (mayCut m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «pinehas-the-brother-of-mar-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 50).take 4 = ["שקלינהו", "לטופריה", "חבטינהו", "לאפיה"]) ∧
    (mayCut true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PinehasAndShmuelCutNails
