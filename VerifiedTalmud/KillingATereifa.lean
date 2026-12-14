import VerifiedTalmud.Catalog
/-! 78a:9–10. The first flag says the victim is a tereifa; the second that the killer is a tereifa; the third that the killing took place before the court. Killing a tereifa is exempt; a tereifa who kills is liable only before the court. The first flag says the testimony can be refuted as conspiratorial; the second that the case depends on witnesses. Witnesses against a tereifa cannot be executed if refuted, so their testimony does not count. -/
namespace Talmud.KillingATereifa
open Catalog

def paragraph9 : List String := ["אמר", "רבא", "ההורג", "את", "הטריפה", "פטור", "וטריפה", "שהרג", "בפני", "ב\"ד", "חייב", "שלא", "בפני", "ב\"ד", "פטור"]
def paragraph10 : List String := ["בפני", "ב\"ד", "(מאי", "טעמא)", "חייב", "דכתי'", "(דברים", "יג,", "ו)", "ובערת", "הרע", "מקרבך", "שלא", "בפני", "ב\"ד", "פטור", "דהויא", "לה", "עדות", "שאי", "אתה", "יכול", "להזימה", "וכל", "עדות", "שאי", "אתה", "יכול", "להזימה", "לא", "שמה", "עדות"]

def words : List String := paragraph9 ++ paragraph10
abbrev killerLiable (victimTereifa : Bool) (killerTereifa beforeCourt : Bool) : Bool := !victimTereifa && (!killerTereifa || beforeCourt)
abbrev testimonyCounts (refutable needsWitnesses : Bool) : Bool := !needsWitnesses || refutable

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "ההורג"]) else
  false

theorem textualCase (k c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 13 = ["ההורג", "את", "הטריפה", "פטור", "וטריפה", "שהרג", "בפני", "ב\"ד", "חייב", "שלא", "בפני", "ב\"ד", "פטור"]) ∧
    (killerLiable true k c = false ∧ killerLiable false true c = c) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 38).take 9 = ["וכל", "עדות", "שאי", "אתה", "יכול", "להזימה", "לא", "שמה", "עדות"]) ∧
    (testimonyCounts r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.KillingATereifa
