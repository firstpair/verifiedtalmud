import VerifiedTalmud.Catalog
/-! 33b:12–13. The first flag marks slaughter by an agent, the second that it was on Shabbat. “Or” (school of Rabbi Yishmael) and “for” (school of Ḥizkiyya) include the agent. Answer to Mar Zutra: his own act incurs the greater penalty, so the payment lapses; the agent’s act does not, so it stands. -/
namespace Talmud.SlaughterThroughAnAgent
open Catalog

def paragraph12 : List String := ["דבי", "רבי", "ישמעאל", "תנא", "או", "לרבות", "את", "השליח", "דבי", "חזקיה", "תנא", "תחת", "לרבות", "את", "השליח"]
def paragraph13 : List String := ["מתקיף", "לה", "מר", "זוטרא", "מי", "איכא", "מידי", "דאילו", "עבד", "איהו", "לא", "מיחייב", "ועביד", "שליח", "ומחייב", "איהו", "לאו", "משום", "דלא", "מיחייב", "אלא", "משום", "דקם", "ליה", "בדרבה", "מיניה"]

def words : List String := paragraph12 ++ paragraph13
abbrev paysFine (byAgent onShabbat : Bool) := byAgent || !onShabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רבי", "ישמעאל"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 9).take 1 = ["חזקיה"]) else
  if p = «mar-zutra» then decide ((words.drop 17).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 4).take 4 = ["או", "לרבות", "את", "השליח"]) ∧
    (paysFine true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 35).take 6 = ["אלא", "משום", "דקם", "ליה", "בדרבה", "מיניה"]) ∧
    (paysFine false true = false ∧ paysFine true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterThroughAnAgent
