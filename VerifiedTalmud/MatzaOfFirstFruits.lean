import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36a:18–19. The first flag says the matza is made of first fruits, the second that it may be eaten in all one’s dwellings. The baraita requires matza eaten in all dwellings, which excludes first fruits, eaten only in Jerusalem. Rabbi Akiva compares matza to bitter herbs, which are never first fruits; so matza of first fruits is invalid whatever else holds. -/
namespace Talmud.MatzaOfFirstFruits
open Catalog

def paragraph18 : List String := ["תנו", "רבנן", "יכול", "יוצא", "אדם", "ידי", "חובתו", "בבכורים", "תלמוד", "לומר", "(שמות", "יב,", "כ)", "בכל", "מושבותיכם", "תאכלו", "מצות", "מצה", "הנאכלת", "בכל", "מושבותיכם", "יצאו", "בכורים", "שאין", "נאכלין", "בכל", "מושבותיכם", "אלא", "בירושלים", "דברי", "רבי", "יוסי", "הגלילי"]
def paragraph19 : List String := ["רבי", "עקיבא", "אומר", "מצה", "ומרור", "מה", "מרור", "שאינו", "בכורים", "אף", "מצה", "שאינה", "בכורים", "אי", "מה", "מרור", "שאין", "במינו", "בכורים", "אף", "מצה", "שאין", "במינה", "בכורים"]

def words : List String := paragraph18 ++ paragraph19
abbrev validMatza (firstFruits eatenEverywhere : Bool) : Bool := !firstFruits && eatenEverywhere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 33).take 3 = ["רבי", "עקיבא", "אומר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((paragraph18.drop 30).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (participant «rabbi-yose-hagelili» = true) ∧
    ((inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 6 = ["יצאו", "בכורים", "שאין", "נאכלין", "בכל", "מושבותיכם"]) ∧
    (validMatza true false = false ∧ validMatza false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (participant «rabbi-yose-hagelili» = true) ∧
    ((inPassage «rabbi-akiva» = true ∧
     (words.drop 38).take 8 = ["מה", "מרור", "שאינו", "בכורים", "אף", "מצה", "שאינה", "בכורים"]) ∧
    (validMatza true e = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MatzaOfFirstFruits
