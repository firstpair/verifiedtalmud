import VerifiedTalmud.Catalog
/-! 32b:12–13. The flags mark prayer against the inclination to idolatry and its nullification. Only both together gave the people the protecting merit likened to a sukka. Ezra is not named in the Hebrew of these words. The flags mark a leader who had the merit of the Land of Israel and one who prayed for the inclination’s removal. Moses lacked the merit and is not faulted; Joshua had it and did not pray. -/
namespace Talmud.JoshuaFaultedForNotPraying
open Catalog

def paragraph12 : List String := ["ואידך", "דבעי", "רחמי", "על", "יצר", "דעבודה", "זרה", "ובטליה", "ואגין", "זכותא", "עלייהו", "כי", "סוכה"]
def paragraph13 : List String := ["והיינו", "דקא", "קפיד", "קרא", "עילויה", "דיהושע", "דבכל", "דוכתא", "כתיב", "יהושע", "והכא", "כתיב", "(נחמיה", "ח,", "יז)", "ישוע", "בשלמא", "משה", "לא", "בעא", "רחמי", "דלא", "הוה", "זכותא", "דארץ", "ישראל", "אלא", "יהושע", "דהוה", "ליה", "זכותא", "דארץ", "ישראל", "אמאי", "לא", "ליבעי", "רחמי"]

def words : List String := paragraph12 ++ paragraph13
abbrev shielded (prayed nullified : Bool) := prayed && nullified
abbrev faulted (hadLandMerit prayedForRemoval : Bool) := hadLandMerit && !prayedForRemoval

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 17).take 2 = ["עילויה", "דיהושע"]) else
  if p = «moses» then decide ((words.drop 29).take 2 = ["בשלמא", "משה"]) else
  false

theorem textualCase (p n : Bool) :
    (inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     (words.drop 1).take 7 = ["דבעי", "רחמי", "על", "יצר", "דעבודה", "זרה", "ובטליה"]) ∧
    (shielded p n = true ↔ p = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     (words.drop 29).take 10 = ["בשלמא", "משה", "לא", "בעא", "רחמי", "דלא", "הוה", "זכותא", "דארץ", "ישראל"]) ∧
    (faulted false p = false ∧ faulted true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.JoshuaFaultedForNotPraying
