import VerifiedTalmud.Catalog
/-! 60b:1. For the plants in Rabbi Ḥanina bar Pappa’s account, compare an express-command test with one also treating divine approval as equivalent to a command. The liability premise depends exactly on the unresolved choice whether to assimilate approval to wording. Neither branch is selected. -/
namespace Talmud.AfterItsKindAndSubsequentApproval
open Catalog

def words : List String := ["לר'", "חנינא", "בר", "פפא", "מהו", "כיון", "דלא", "כתב", "בהו", "למינהו", "לא", "מיחייב", "או", "דילמא", "כיון", "דהסכים", "אידיהו", "כמאן", "דכתיב", "בהו", "למינהו", "דמיא", "תיקו:"]

abbrev binding163 (written approved assimilate : Bool) := written || (approved && assimilate)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 1).take 3 = ["חנינא", "בר", "פפא"]) else
  false

theorem textualCase (w a : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 5).take 7 = ["כיון", "דלא", "כתב", "בהו", "למינהו", "לא", "מיחייב"] ∧
     (words.drop 12).take 10 = ["או", "דילמא", "כיון", "דהסכים", "אידיהו", "כמאן", "דכתיב", "בהו", "למינהו", "דמיא"]) ∧
    (binding163 w a false ≠ binding163 w a true ↔ w = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

theorem consequence (choice : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 17).take 6 = ["כמאן", "דכתיב", "בהו", "למינהו", "דמיא", "תיקו:"]) ∧
    (binding163 false true choice = choice) := by
  refine ⟨by decide, ?_⟩
  cases choice <;> decide

end Talmud.AfterItsKindAndSubsequentApproval
