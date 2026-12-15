import VerifiedTalmud.Catalog
/-! 71a:8–9. Assume the theft and remaining payment conditions. Compare personal action alone with the inclusion of a commissioned act. Associate the last two derivations with the teachers whose schools are cited, preserving their distinct textual grounds. -/
namespace Talmud.MultipleDerivationsForAnAgent
open Catalog

def paragraph8 : List String := ["אמר", "רבא", "שאני", "הכא", "דאמר", "קרא", "(שמות", "כא,", "לז)", "וטבחו", "ומכרו", "מה", "מכירה", "ע\"י", "אחר", "אף", "טביחה", "ע\"י", "אחר"]
def paragraph9 : List String := ["דבי", "ר'", "ישמעאל", "תנא", "או", "לרבות", "את", "השליח", "דבי", "חזקיה", "תנא", "תחת", "לרבות", "את", "השליח"]

def words : List String := paragraph8 ++ paragraph9
abbrev derivations := [(«rava»,"analogy"), («rabbi-yishmael-b-elisha»,"או"), («hizkiyah-b-hiyya»,"תחת")]
abbrev included (own agent : Bool) := own || agent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 2 = ["ר'", "ישמעאל"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 28).take 1 = ["חזקיה"]) else
  false

theorem textualCase (o a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"] ∧
     (words.drop 11).take 8 = ["מה", "מכירה", "ע\"י", "אחר", "אף", "טביחה", "ע\"י", "אחר"]) ∧
    (included o a ≠ o ↔ o = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 23).take 4 = ["או", "לרבות", "את", "השליח"] ∧
     (words.drop 30).take 4 = ["תחת", "לרבות", "את", "השליח"]) ∧
    ((derivations.drop 1).map Prod.snd = ["או","תחת"] ∧ (derivations.map Prod.snd).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MultipleDerivationsForAnAgent
