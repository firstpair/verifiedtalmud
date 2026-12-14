import VerifiedTalmud.Catalog
/-! 110a:5. The flags mark a host who knows the law and a dish made of udder. Rav Yitzḥak bar Yosef ate, relying on the host; Ravin did not. Rav Pappi’s wife was the daughter of Rabbi Yitzḥak Nappaḥa and would not have made the dish without learning that it was allowed. -/
namespace Talmud.DishOfUdderAtRavPappis
open Catalog

def words : List String := ["רבין", "ורב", "יצחק", "בר", "יוסף", "איקלעו", "לבי", "רב", "פפי", "אייתו", "לקמייהו", "תבשילא", "דכחל", "רב", "יצחק", "בר", "יוסף", "אכל", "רבין", "לא", "אכל", "אמר", "אביי", "רבין", "תכלא", "אמאי", "לא", "אכל", "מכדי", "דביתהו", "דרב", "פפי", "ברתיה", "דר'", "יצחק", "נפחא", "הואי", "ור\"י", "נפחא", "מריה", "דעובדא", "הוה", "אי", "לאו", "דשמיע", "לה", "מבי", "נשא", "לא", "הוה", "עבדא"]

abbrev mayEat (hostKnowsLaw fromUdder : Bool) : Bool := hostKnowsLaw || !fromUdder

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 0).take 3 = ["רבין", "ורב", "יצחק"]) else
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 14).take 4 = ["יצחק", "בר", "יוסף", "אכל"]) else
  if p = «rav-pappi» then decide ((words.drop 6).take 3 = ["לבי", "רב", "פפי"]) else
  if p = «abaye» then decide ((words.drop 21).take 3 = ["אמר", "אביי", "רבין"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 35).take 2 = ["נפחא", "הואי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 13).take 8 = ["רב", "יצחק", "בר", "יוסף", "אכל", "רבין", "לא", "אכל"]) ∧
    (mayEat k false = true ∧ mayEat false true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (f : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 42).take 9 = ["אי", "לאו", "דשמיע", "לה", "מבי", "נשא", "לא", "הוה", "עבדא"]) ∧
    (mayEat true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DishOfUdderAtRavPappis
