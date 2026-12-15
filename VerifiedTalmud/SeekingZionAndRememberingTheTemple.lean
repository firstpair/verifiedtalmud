import VerifiedTalmud.Catalog
import VerifiedTalmud.DawnInTwoOmerYears
/-! 41a:8. Distinguish the speaker from the name in the scriptural reference. Read the lament as describing an unmet duty, as the interpreter proposes. -/
namespace Talmud.SeekingZionAndRememberingTheTemple
open Catalog

def words : List String := ["גמ׳", "מנא", "לן", "דעבדינן", "זכר", "למקדש", "א\"ר", "יוחנן", "דאמר", "קרא", "(ירמיהו", "ל,", "יז)", "כי", "אעלה", "ארוכה", "לך", "וממכותיך", "ארפאך", "נאם", "ה'", "כי", "נדחה", "קראו", "לך", "ציון", "היא", "דורש", "אין", "לה", "דורש", "אין", "לה", "מכלל", "דבעיא", "דרישה:"]

abbrev attribution := («rabbi-yochanan-b-napacha», «jeremiah»)
abbrev unmet (required sought : Bool) := required && !sought

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «jeremiah» then decide ((words.drop 10).take 1 = ["(ירמיהו"]) else
  false

abbrev parallelWords := (words.drop 8).take 22

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 6).take 7 = ["א\"ר", "יוחנן", "דאמר", "קרא", "(ירמיהו", "ל,", "יז)"] ∧
     (words.drop 25).take 5 = ["ציון", "היא", "דורש", "אין", "לה"] ∧
     parallelWords = ((Talmud.DawnInTwoOmerYears.paragraph18).drop 5).take 22) ∧
    (attribution = («rabbi-yochanan-b-napacha», «jeremiah») ∧ «rabbi-yochanan-b-napacha» ≠ «jeremiah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 30).take 6 = ["דורש", "אין", "לה", "מכלל", "דבעיא", "דרישה:"]) ∧
    (unmet r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SeekingZionAndRememberingTheTemple
