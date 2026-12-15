import VerifiedTalmud.Catalog
/-! 61b:5–6. The first flag marks Rabbi Yoḥanan’s wording, the second a key or seal. On his wording the wine is permitted even without them. Flags: the Rabbis’ view, a key or seal, a watchman. The first tanna accepts a key or seal; the Rabbis require a watchman. -/
namespace Talmud.KeyOrSealInAnotherCourtyard
open Catalog

def paragraph5 : List String := ["חכמים", "אהייא", "אילימא", "אסיפא", "תנא", "קמא", "נמי", "מיסר", "קא", "אסר", "ואלא", "ארישא", "דסיפא", "והא", "קאמר", "ליה", "ר'", "יוחנן", "לתנא", "תני", "אע\"פ", "שאין", "מפתח", "וחותם", "בידו"]
def paragraph6 : List String := ["ואלא", "אסיפא", "דרישא", "דקאמר", "ת\"ק", "בחצר", "אחרת", "מותר", "והוא", "שמפתח", "וחותם", "בידו", "וחכמים", "אומרים", "לעולם", "אסור", "עד", "שיהא", "שומר", "יושב", "ומשמר", "או", "עד", "שיבא", "ממונה", "הבא", "לקיצין"]

def words : List String := paragraph5 ++ paragraph6
abbrev firstClause (yochananVersion keyOrSeal : Bool) : Bool := yochananVersion || keyOrSeal
abbrev permitted (rabbis keyOrSeal watchman : Bool) : Bool := if rabbis then watchman else keyOrSeal || watchman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 1 = ["יוחנן"]) else
  false

theorem textualCase (y k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 6 = ["תני", "אע\"פ", "שאין", "מפתח", "וחותם", "בידו"]) ∧
    (firstClause y k = true ↔ y = true ∨ k = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases k <;> decide

theorem consequence (r k w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 7 = ["בחצר", "אחרת", "מותר", "והוא", "שמפתח", "וחותם", "בידו"]) ∧
    (permitted r k w = true ↔ (r = true ∧ w = true) ∨ (r = false ∧ (k = true ∨ w = true))) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases k <;> cases w <;> decide

end Talmud.KeyOrSealInAnotherCourtyard
