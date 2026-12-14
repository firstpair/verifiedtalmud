import VerifiedTalmud.Catalog
/-! 63a:8. The flags mark that they were in the place of Rav Aḥa bar Yaakov’s authority and that a slaughter was planned. The model takes his showing the knife, rather than checking it himself, as deference to that authority. A third-born calf: count the firstborn as 1 and two more births after it. -/
namespace Talmud.ThirdBornCalfInAnotherPlace
open Catalog

def words : List String := ["רבי", "אלעזר", "מהגרוניא", "ורב", "אבא", "בר", "תחליפא", "איקלעו", "לבי", "רב", "אחא", "בריה", "דרב", "איקא", "באתריה", "דרב", "אחא", "בר", "יעקב", "בעי", "רב", "אחא", "בריה", "דרב", "איקא", "למיעבד", "להו", "עיגלא", "תילתא", "אייתי", "סכינא", "וקא", "מחוי", "להו"]

abbrev showsKnife (inTeachersPlace slaughters : Bool) := inTeachersPlace && slaughters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-of-hagronya» then decide ((words.drop 0).take 3 = ["רבי", "אלעזר", "מהגרוניא"]) else
  if p = «rav-abba-b-tachlifa» then decide ((words.drop 3).take 4 = ["ורב", "אבא", "בר", "תחליפא"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 19).take 6 = ["בעי", "רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 14).take 5 = ["באתריה", "דרב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rabbi-elazar-of-hagronya» = true ∧
     inPassage «rav-abba-b-tachlifa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 14).take 5 = ["באתריה", "דרב", "אחא", "בר", "יעקב"] ∧
     (words.drop 29).take 5 = ["אייתי", "סכינא", "וקא", "מחוי", "להו"]) ∧
    (showsKnife t s = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (firstborn later : Nat) :
    (inPassage «rabbi-elazar-of-hagronya» = true ∧
     inPassage «rav-abba-b-tachlifa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 25).take 4 = ["למיעבד", "להו", "עיגלא", "תילתא"]) ∧
    (firstborn = 1 → later = 2 → firstborn + later = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirdBornCalfInAnotherPlace
