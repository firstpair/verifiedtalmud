import VerifiedTalmud.Catalog
/-! 25a:1–2. The first flag says the rumor persists. The second says there are witnesses to the unseemly matter. The two rulings are reconciled: Rabbi’s applies to a persisting rumor without witnesses, Rav’s where the rumor ceased and there are witnesses. -/
namespace Talmud.RumorAndWitnesses
open Catalog

def paragraph1 : List String := ["מנעלים", "הפוכים", "תחת", "המטה", "אמר", "רבי", "הואיל", "ומכוער", "הדבר", "תצא", "מנעלים", "הפוכים", "ליחזי", "דמאן", "נינהו", "אלא", "מקום", "מנעלים", "הפוכים", "(תחת", "המטה", "א\"ר", "הואיל", "ומכוער", "הדבר", "תצא)"]
def paragraph2 : List String := ["והלכתא", "כוותיה", "דרב", "והלכתא", "כוותיה", "דרבי", "קשיא", "הלכתא", "אהלכתא", "לא", "קשיא", "הא", "בקלא", "דפסיק", "הא", "בקלא", "דלא", "פסיק", "קלא", "דלא", "פסיק", "וליכא", "עדים", "כרבי", "קלא", "דפסיק", "ואיכא", "עדים", "כרב"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustLeave (rumorPersists witnesses : Bool) := rumorPersists || witnesses

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 3 = ["אמר", "רבי", "הואיל"]) else
  if p = «rav» then decide ((words.drop 27).take 2 = ["כוותיה", "דרב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 4 = ["הואיל", "ומכוער", "הדבר", "תצא"]) ∧
    (mustLeave true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 50).take 5 = ["קלא", "דפסיק", "ואיכא", "עדים", "כרב"]) ∧
    (mustLeave false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RumorAndWitnesses
