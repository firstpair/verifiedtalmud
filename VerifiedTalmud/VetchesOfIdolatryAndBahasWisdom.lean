import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29a:5–6. The flags record that the animal was set aside for idolatry and that it was fed vetches of idolatry. Rabbi Abba notes that Ulla says the same. The first flag selects Rabbi Abba’s view, the other two record learning in Babylonia and in the Land of Israel. Rabbi Abba credits the Land of Israel; Rav Yitzḥak says both. -/
namespace Talmud.VetchesOfIdolatryAndBahasWisdom
open Catalog

def paragraph5 : List String := ["בהא", "אמר", "רבי", "יוחנן", "עד", "שיאכילוהו", "כרשיני", "עבודת", "כוכבים", "אמר", "ליה", "רבי", "אבא", "לבהא", "מפלגיתו", "אתון", "אעולא", "א\"ל", "לא", "עולא", "נמי", "כי", "קאמר", "הוא", "דשפי", "ליה", "כרשיני", "עבודת", "כוכבים"]
def paragraph6 : List String := ["א\"ר", "אבא", "ידע", "בהא", "לשנויי", "שמעתא", "ואי", "לא", "דסליק", "התם", "לא", "הוה", "ידע", "דארץ", "ישראל", "גרמה", "ליה", "אמר", "ליה", "רב", "יצחק", "בהא", "מיכן", "ומיכן", "הוה"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbiddenSetAside (designated fedVetches : Bool) := designated && fedVetches
abbrev knows (abbaView fromBabylonia fromIsrael : Bool) := if abbaView then fromIsrael else fromBabylonia && fromIsrael

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 5 = ["בהא", "אמר", "רבי", "יוחנן", "עד"]) else
  if p = «rabbi-abba» then decide ((words.drop 9).take 5 = ["אמר", "ליה", "רבי", "אבא", "לבהא"]) else
  if p = «ulla» then decide ((words.drop 19).take 4 = ["עולא", "נמי", "כי", "קאמר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «baha» then decide ((paragraph5.drop 0).take 2 = ["בהא", "אמר"]) else
  if p = «rabbi-yitzhak» then decide ((paragraph6.drop 19).take 2 = ["רב", "יצחק"]) else
  false

theorem textualCase (f : Bool) :
    (participant «baha» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 4).take 5 = ["עד", "שיאכילוהו", "כרשיני", "עבודת", "כוכבים"]) ∧
    (forbiddenSetAside true f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b i : Bool) :
    (participant «baha» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 51).take 3 = ["מיכן", "ומיכן", "הוה"]) ∧
    (knows false b i = true ↔ b = true ∧ i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> decide

end Talmud.VetchesOfIdolatryAndBahasWisdom
