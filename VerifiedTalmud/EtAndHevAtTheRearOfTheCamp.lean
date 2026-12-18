import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.ArnonReportSequence
/-! 54a:16. Follow the baraita’s reading of the verse as two names. The second occurrence is in its exposition. The conjunction is attached to Hev. These readings are confined to the Arnon account. The account continues at 54b:1. Et and Hev see and then report before Israel sings. Count ordered narrative steps, leaving elapsed time unspecified. -/
namespace Talmud.EtAndHevAtTheRearOfTheCamp
open Catalog

def words : List String := ["אלא", "מעברות", "נחלי", "ארנון", "מנלן", "דכתיב", "(במדבר", "כא,", "יד)", "על", "כן", "יאמר", "בספר", "מלחמות", "ה'", "את", "והב", "בסופה", "וגו'", "תנא", "את", "והב", "בסופה", "שני", "מצורעים", "היו", "דהוו", "מהלכין", "בסוף", "מחנה", "ישראל", "כי", "הוו", "קא", "חלפי", "ישראל", "אתו", "אמוראי"]

abbrev rear1477 := [«et-at-arnon»,«hev-at-arnon»]
abbrev sequence1477 := Talmud.ArnonReportSequence.events

def inPassage (p : Person) : Bool :=
  if p = «et-at-arnon» then decide ((words.drop 20).take 1 = ["את"]) else
  if p = «hev-at-arnon» then decide ((words.drop 21).take 1 = ["והב"]) else
  false

theorem textualCase  :
    (inPassage «et-at-arnon» = true ∧
     inPassage «hev-at-arnon» = true ∧
     (words.drop 19).take 12 = ["תנא", "את", "והב", "בסופה", "שני", "מצורעים", "היו", "דהוו", "מהלכין", "בסוף", "מחנה", "ישראל"]) ∧
    (rear1477.Nodup ∧ rear1477.length = 2 ∧ «et-at-arnon» ≠ «hev-at-arnon») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a m v r s : Nat) :
    (inPassage «et-at-arnon» = true ∧
     inPassage «hev-at-arnon» = true ∧
     (words.drop 26).take 10 = ["דהוו", "מהלכין", "בסוף", "מחנה", "ישראל", "כי", "הוו", "קא", "חלפי", "ישראל"]) ∧
    (sequence1477 a m v r s → m + 3 ≤ s ∧ (s = m + 3 → v = m + 1 ∧ r = m + 2)) := by
  refine ⟨by decide, ?_⟩
  unfold sequence1477 Talmud.ArnonReportSequence.events
  omega

end Talmud.EtAndHevAtTheRearOfTheCamp
