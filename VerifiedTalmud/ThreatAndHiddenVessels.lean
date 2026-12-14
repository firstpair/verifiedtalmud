import VerifiedTalmud.Catalog
/-! 46a:14–16. The flags record the threat and the palm found cut. People exaggerate and do not act. The flag marks vessels that can be carried under a cloak. Rav Yehuda’s case of being seen hiding them is quoted and not modeled. -/
namespace Talmud.ThreatAndHiddenVessels
open Catalog

def paragraph14 : List String := ["נגזל", "כיצד", "היו", "מעידין", "אותו", "שנכנס", "לביתו", "למשכנו", "כו':", "ודלמא", "לא", "משכנו", "מי", "לא", "אמר", "רב", "נחמן", "האי", "מאן", "דנקיט", "נרגא", "בידיה", "ואמר", "איזיל", "ואקטליה", "לדקלא", "דפלניא", "ואשתכח", "דקטיל", "ושדי", "לא", "אמרינן", "דהוא", "קטליה"]
def paragraph15 : List String := ["אלמא", "עביד", "איניש", "דגזים", "ולא", "עביד", "הכא", "נמי", "דגזים", "ולא", "עביד", "אימא", "ומשכנו", "וליחזי", "מאי", "משכנו", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "בטוענו", "כלים", "הניטלין", "תחת", "כנפיו"]
def paragraph16 : List String := ["אמר", "רב", "יהודה", "ראוהו", "שהטמין", "כלים", "תחת", "כנפיו", "ויצא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev presumed (_threat _found : Bool) := false
abbrev claimHeard (concealable : Bool) := concealable

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 16).take 1 = ["נחמן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 51).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 57).take 1 = ["יוחנן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 65).take 1 = ["יהודה"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 19).take 3 = ["דנקיט", "נרגא", "בידיה"] ∧
     (words.drop 30).take 4 = ["לא", "אמרינן", "דהוא", "קטליה"]) ∧
    (presumed t f = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 58).take 5 = ["בטוענו", "כלים", "הניטלין", "תחת", "כנפיו"] ∧
     (words.drop 66).take 6 = ["ראוהו", "שהטמין", "כלים", "תחת", "כנפיו", "ויצא"]) ∧
    (claimHeard c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThreatAndHiddenVessels
