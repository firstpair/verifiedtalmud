import VerifiedTalmud.Catalog
/-! 80b:6–7. If he changed his name or hers, or their towns, she must leave both men, whatever the dating. Flags: names changed; document dated by the town official. Had it been Rabbi Meir’s, it would have been listed together with his other rules; so even the Rabbis, who accept dating by the town official, hold that changed names invalidate it. -/
namespace Talmud.RavAshiOnChangedNames
open Catalog

def paragraph6 : List String := ["אמר", "רב", "אשי", "אף", "אנן", "נמי", "תנינא", "שינה", "שמו", "ושמה", "שם", "עירו", "ושם", "עירה", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה"]
def paragraph7 : List String := ["הא", "מאן", "קתני", "לה", "אילימא", "ר\"מ", "ליערבינהו", "וליתנינהו", "אלא", "ש\"מ", "רבנן", "ש\"מ:"]

def words : List String := paragraph6 ++ paragraph7
abbrev mustLeave (changedNames datedByOfficial : Bool) := changedNames

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 10 = ["שינה", "שמו", "ושמה", "שם", "עירו", "ושם", "עירה", "תצא", "מזה", "ומזה"]) ∧
    (mustLeave true o = true ∧ mustLeave false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 21).take 8 = ["הא", "מאן", "קתני", "לה", "אילימא", "ר\"מ", "ליערבינהו", "וליתנינהו"]) ∧
    (mustLeave true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavAshiOnChangedNames
