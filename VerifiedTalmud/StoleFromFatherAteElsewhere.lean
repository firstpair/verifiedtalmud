import VerifiedTalmud.Catalog
/-! 71a:5–7. The flags mark food stolen from his father and eating on others’ property. Eating at home he is afraid of being caught, so he is not yet a glutton. Only when he steals from his father, which is easy for him, and eats on others’ property, where he is not afraid. -/
namespace Talmud.StoleFromFatherAteElsewhere
open Catalog

def paragraph5 : List String := ["גמ׳", "גנב", "משל", "אביו", "ואכל", "ברשות", "אביו", "אע\"ג", "דשכיח", "ליה", "בעית"]
def paragraph6 : List String := ["משל", "אחרים", "ואכל", "ברשות", "אחרים", "אע\"ג", "דלא", "בעית", "לא", "שכיח", "ליה", "וכל", "שכן", "משל", "אחרים", "ואכל", "ברשות", "אביו", "דלא", "שכיח", "ליה", "ובעית"]
def paragraph7 : List String := ["עד", "שיגנוב", "משל", "אביו", "ויאכל", "ברשות", "אחרים", "דשכיח", "ליה", "ולא", "בעית:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev rebelliousSon (fromFather onOthersProperty : Bool) := fromFather && onOthersProperty

theorem textualCase (o : Bool) :
    ((words.drop 1).take 6 = ["גנב", "משל", "אביו", "ואכל", "ברשות", "אביו"]) ∧
    (rebelliousSon true false = false ∧ rebelliousSon false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    ((words.drop 33).take 7 = ["עד", "שיגנוב", "משל", "אביו", "ויאכל", "ברשות", "אחרים"]) ∧
    (rebelliousSon true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoleFromFatherAteElsewhere
