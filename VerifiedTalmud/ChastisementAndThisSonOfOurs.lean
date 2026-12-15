import VerifiedTalmud.Catalog
/-! 71b:3–4. Track the shared verb for chastisement, its connection to son within one verse, and the shared noun in the verse about lashes. Test only this route of inference. The first coordinate requires the original judges to recognize the case. The second requires parents able to point out their son. -/
namespace Talmud.ChastisementAndThisSonOfOurs
open Catalog

def paragraph3 : List String := ["מלקות", "בבן", "סורר", "ומורה", "היכא", "כתיבא", "כדר'", "אבהו", "דאמר", "ר'", "אבהו", "למדנו", "(דברים", "כב,", "יח)", "ויסרו", "(דברים", "כא,", "יח)", "מויסרו", "ויסרו", "(דברים", "כא,", "יח)", "מבן", "ובן", "(דברים", "כה,", "ב)", "מבן", "והיה", "אם", "בן", "הכות", "הרשע:"]
def paragraph4 : List String := ["חזר", "וקלקל", "נידון", "בכ\"ג", "[וכו']:", "האי", "מבעי", "ליה", "זה", "ולא", "סומין", "אם", "כן", "לכתוב", "בננו", "הוא", "מאי", "בננו", "זה", "שמע", "מינה", "תרתי:"]

def words : List String := paragraph3 ++ paragraph4
abbrev derived (sameVerb sameVerse sameNoun : Bool) := sameVerb && sameVerse && sameNoun
abbrev requirements (pointing : Bool) := (true,pointing)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 3 = ["דאמר", "ר'", "אבהו"]) else
  false

theorem textualCase (v c n : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 11).take 1 = ["למדנו"] ∧
     (words.drop 19).take 2 = ["מויסרו", "ויסרו"] ∧
     (words.drop 24).take 2 = ["מבן", "ובן"] ∧
     (words.drop 29).take 6 = ["מבן", "והיה", "אם", "בן", "הכות", "הרשע:"]) ∧
    (derived v c n = true ↔ v = true ∧ c = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases c <;> cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 43).take 3 = ["זה", "ולא", "סומין"] ∧
     (words.drop 46).take 11 = ["אם", "כן", "לכתוב", "בננו", "הוא", "מאי", "בננו", "זה", "שמע", "מינה", "תרתי:"]) ∧
    (requirements false = (true,false) ∧ requirements true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChastisementAndThisSonOfOurs
