import VerifiedTalmud.Catalog
/-! 126b:9–10. Whether lacking the piercing is like lacking an act. Flags: intention to pierce; actually pierced. The asker, Rav Oshaya, is not linked: the catalog merges that spelling with Rabbi Oshaya. Lacking a piercing is not like lacking an act, so the intention suffices. -/
namespace Talmud.IntentionToPierceTheThighbone
open Catalog

def paragraph9 : List String := ["בעי", "רב", "אושעיא", "חישב", "עליה", "לנוקבה", "ולא", "ניקבה", "מהו", "מחוסר", "נקיבה", "כמחוסר", "מעשה", "דמי", "או", "לא"]
def paragraph10 : List String := ["הדר", "פשטה", "מחוסר", "נקיבה", "לאו", "כמחוסר", "מעשה", "דמי:"]

def words : List String := paragraph9 ++ paragraph10
abbrev susceptible (intendedToPierce pierced : Bool) := pierced || intendedToPierce

theorem textualCase (p : Bool) :
    ((words.drop 3).take 6 = ["חישב", "עליה", "לנוקבה", "ולא", "ניקבה", "מהו"]) ∧
    (susceptible false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 16).take 7 = ["הדר", "פשטה", "מחוסר", "נקיבה", "לאו", "כמחוסר", "מעשה"]) ∧
    (susceptible true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IntentionToPierceTheThighbone
