import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:2–3. The flags mark the first to open the womb and the first male. After a male by caesarean section, the next male opens the womb but is not the first male. There the male is first of the males and first of the womb, so the reading he challenges would sanctify it; hence the Gemara returns to Abaye’s explanation. -/
namespace Talmud.FemaleByCaesareanThenMale
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "רב", "אחא", "מדפתי", "לרבינא", "אי", "סלקא", "דעתך", "בכור", "לדבר", "אחד", "הוי", "בכור", "תינח", "היכא", "דיצא", "זכר", "יוצא", "דופן", "וזכר", "דרך", "רחם", "דלא", "קדוש", "דאימעוט", "לידה", "מבכור", "דבכור", "לרחמים", "איכא", "בכור", "לזכרים", "ליכא"]
def paragraph3 : List String := ["אלא", "היכא", "דיצתה", "נקבה", "דרך", "דופן", "וזכר", "דרך", "רחם", "ליקדש", "דהא", "איכא", "בכור", "לזכרים", "ובכור", "לרחם", "אלא", "מחוורתא", "כדאביי:"]

def words : List String := paragraph2 ++ paragraph3
abbrev sanctified (firstOfWomb firstMale : Bool) := firstOfWomb && firstMale

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 2).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 5).take 1 = ["לרבינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 29).take 5 = ["לרחמים", "איכא", "בכור", "לזכרים", "ליכא"]) ∧
    (sanctified w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w m : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 45).take 5 = ["איכא", "בכור", "לזכרים", "ובכור", "לרחם"]) ∧
    (sanctified w m = true ↔ (w = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

end Talmud.FemaleByCaesareanThenMale
