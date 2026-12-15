import VerifiedTalmud.Catalog
/-! 11a:5. His interpretation reads the whole verse in reference to the Divine Presence. The list records seven successive words explained by parallels. After standing, sister and distance, four more glosses complete the exposition. The edition renders them as knowing what would be done to him. -/
namespace Talmud.SevenPhrasesOfTheWatchingPresence
open Catalog

def words : List String := ["(שמות", "ב,", "ד)", "ותתצב", "אחותו", "מרחוק", "א\"ר", "יצחק", "פסוק", "זה", "כולו", "על", "שם", "שכינה", "נאמר", "ותתצב", "דכתיב", "(שמואל", "א", "ג,", "י)", "ויבא", "ה'", "ויתיצב", "וגו'", "אחותו", "דכתיב", "(משלי", "ז,", "ד)", "אמור", "לחכמה", "אחותי", "את", "מרחוק", "דכתיב", "(ירמיהו", "לא,", "ג)", "מרחוק", "ה'", "נראה", "לי", "לדעת", "דכתיב", "(שמואל", "א", "ב,", "ג)", "כי", "אל", "דעות", "ה'", "מה", "דכתיב", "(דברים", "י,", "יב)", "מה", "ה'", "אלהיך", "שואל", "מעמך", "יעשה", "דכתיב", "(עמוס", "ג,", "ז)", "כי", "לא", "יעשה", "[ה']", "אלהים", "דבר", "לו", "דכתי'", "(שופטים", "ו,", "כד)", "ויקרא", "לו", "ה'", "שלום"]

abbrev phrases := ["ותתצב","אחותו","מרחוק","לדעת","מה","יעשה","לו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 2 = ["א\"ר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 7 = ["פסוק", "זה", "כולו", "על", "שם", "שכינה", "נאמר"]) ∧
    (phrases.length = 7 ∧ phrases.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 43).take 2 = ["לדעת", "דכתיב"] ∧
     (words.drop 53).take 2 = ["מה", "דכתיב"] ∧
     (words.drop 63).take 2 = ["יעשה", "דכתיב"] ∧
     (words.drop 74).take 2 = ["לו", "דכתי'"]) ∧
    (phrases.drop 3 = ["לדעת","מה","יעשה","לו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenPhrasesOfTheWatchingPresence
