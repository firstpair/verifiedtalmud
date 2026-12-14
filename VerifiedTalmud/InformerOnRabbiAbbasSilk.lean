import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 117b:4–5. Rabbi Abbahu, Rabbi Ḥanina bar Pappi and Rabbi Yitzḥak Nappaḥa, and Rabbi Il’a sat with them; the list keeps that order. A judge who erred and whose ruling was acted on: what he did stands and he pays from his own property; the flags mark the error and the act on the ruling. -/
namespace Talmud.InformerOnRabbiAbbasSilk
open Catalog

def paragraph4 : List String := ["ההוא", "דאחוי", "אמטכסא", "דר'", "אבא", "יתיב", "ר'", "אבהו", "ור'", "חנינא", "בר", "פפי", "ור'", "יצחק", "נפחא", "ויתיב", "ר'", "אילעא", "גבייהו"]
def paragraph5 : List String := ["סבור", "לחיוביה", "מהא", "דתנן", "דן", "את", "הדין", "זיכה", "את", "החייב", "וחייב", "את", "הזכאי", "טימא", "את", "הטהור", "וטיהר", "את", "הטמא", "מה", "שעשה", "עשוי", "וישלם", "מביתו"]

def words : List String := paragraph4 ++ paragraph5
abbrev bench : List Person := [«rabbi-abahu», «rabbi-hanina-b-pappa1», «rabbi-yitzhak-nappaha», «rabbi-ilaa»]
abbrev mustPay (erred actedOnRuling : Bool) : Bool := erred && actedOnRuling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 3).take 2 = ["דר'", "אבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 6).take 2 = ["ר'", "אבהו"]) else
  if p = «rabbi-hanina-b-pappa1» then decide ((words.drop 9).take 3 = ["חנינא", "בר", "פפי"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 13).take 2 = ["יצחק", "נפחא"]) else
  if p = «rabbi-ilaa» then decide ((words.drop 16).take 2 = ["ר'", "אילעא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-pappa1» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (words.drop 15).take 4 = ["ויתיב", "ר'", "אילעא", "גבייהו"]) ∧
    (bench.length = 4 ∧ bench.getLast? = some «rabbi-ilaa») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-pappa1» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (words.drop 38).take 5 = ["מה", "שעשה", "עשוי", "וישלם", "מביתו"]) ∧
    (mustPay true a = a ∧ mustPay false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.InformerOnRabbiAbbasSilk
