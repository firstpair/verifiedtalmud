import VerifiedTalmud.Catalog
/-! 78a:11–12. The flag marks an act done before the court. Before the court he is liable; elsewhere exempt, since testimony about a tereifa cannot be refuted by conspiring witnesses. The flags mark a victim who is a tereifa and pleasure in the act. One might treat it like intercourse with the dead; but liability is for the pleasure, which is present. -/
namespace Talmud.TereifaWhoSodomizedBeforeTheCourt
open Catalog

def paragraph11 : List String := ["ואמר", "רבא", "הרובע", "את", "הטריפה", "חייב", "טריפה", "שרבע", "בפני", "ב\"ד", "חייב", "שלא", "בפני", "ב\"ד", "פטור", "בפני", "ב\"ד", "חייב", "דכתיב", "ובערת", "הרע", "מקרבך", "שלא", "בפני", "ב\"ד", "פטור", "דהויא", "לה", "עדות", "שאי", "אתה", "יכול", "להזימה"]
def paragraph12 : List String := ["הא", "תו", "למה", "לי", "היינו", "הך", "הרובע", "את", "הטריפה", "איצטריכא", "ליה", "מהו", "דתימא", "ליהוי", "כמאן", "דמשמש", "מת", "וליפטר", "קמ\"ל", "דמשום", "הנאה", "הוא", "והא", "אית", "ליה", "הנאה"]

def words : List String := paragraph11 ++ paragraph12
abbrev liable (beforeCourt : Bool) : Bool := beforeCourt
abbrev liableForPleasure (victimTereifa pleasure : Bool) : Bool := pleasure

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 9 = ["טריפה", "שרבע", "בפני", "ב\"ד", "חייב", "שלא", "בפני", "ב\"ד", "פטור"]) ∧
    (liable true = true ∧ liable false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 44).take 11 = ["מהו", "דתימא", "ליהוי", "כמאן", "דמשמש", "מת", "וליפטר", "קמ\"ל", "דמשום", "הנאה", "הוא"]) ∧
    (liableForPleasure t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TereifaWhoSodomizedBeforeTheCourt
