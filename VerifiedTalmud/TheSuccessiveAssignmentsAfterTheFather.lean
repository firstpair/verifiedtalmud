import VerifiedTalmud.Catalog
/-! 29a:11–12. The discussion moves from the father’s duty to the court and then to the person himself. Each move assumes the previous duty was unfulfilled. The passage separately excludes a maternal obligation. In the stated sequence the court can discharge the obligation before the final stage. -/
namespace Talmud.TheSuccessiveAssignmentsAfterTheFather
open Catalog

def paragraph11 : List String := ["למולו", "מנלן", "דכתיב", "(בראשית", "כא,", "ד)", "וימל", "אברהם", "את", "יצחק", "בנו", "והיכא", "דלא", "מהליה", "אבוה", "מיחייבי", "בי", "דינא", "למימהליה", "דכתיב", "(בראשית", "יז,", "י)", "המול", "לכם", "כל", "זכר", "והיכא", "דלא", "מהליה", "בי", "דינא", "מיחייב", "איהו", "למימהל", "נפשיה", "דכתיב", "(בראשית", "יז,", "יד)", "וערל", "זכר", "אשר", "לא", "ימול", "את", "בשר", "ערלתו", "ונכרתה"]
def paragraph12 : List String := ["איהי", "מנלן", "דלא", "מיחייבא", "דכתיב", "(בראשית", "כא,", "ד)", "כאשר", "צוה", "אותו", "אלהים", "אותו", "ולא", "אותה"]

def words : List String := paragraph11 ++ paragraph12
abbrev reachesCourt107 (fatherActed : Bool) := !fatherActed
abbrev reachesSelf107 (fatherActed courtActed : Bool) := reachesCourt107 fatherActed && !courtActed

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 7).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 9).take 1 = ["יצחק"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 6).take 5 = ["וימל", "אברהם", "את", "יצחק", "בנו"] ∧
     (words.drop 11).take 7 = ["והיכא", "דלא", "מהליה", "אבוה", "מיחייבי", "בי", "דינא"] ∧
     (words.drop 27).take 7 = ["והיכא", "דלא", "מהליה", "בי", "דינא", "מיחייב", "איהו"]) ∧
    (reachesSelf107 f c = true ↔ f = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (f c : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 11).take 4 = ["והיכא", "דלא", "מהליה", "אבוה"] ∧
     (words.drop 49).take 4 = ["איהי", "מנלן", "דלא", "מיחייבא"] ∧
     (words.drop 61).take 3 = ["אותו", "ולא", "אותה"]) ∧
    (reachesCourt107 f = true ∧ reachesSelf107 f c = false ↔ f = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

end Talmud.TheSuccessiveAssignmentsAfterTheFather
