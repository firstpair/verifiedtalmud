import VerifiedTalmud.Catalog
/-! 20b:3–4. The flags mark slaughter (rather than pinching) and a bird. Learned from an animal, everything is as for an animal, so ripping the simanim disqualifies. Ripping does not disqualify only in pinching a bird; in slaughter it does. Ravin bar Kisi, who told this to Ravina, has no catalog entry. -/
namespace Talmud.RippingTheSimanimOfABird
open Catalog

def paragraph3 : List String := ["אלא", "למ\"ד", "אין", "שחיטה", "לעוף", "מן", "התורה", "אלא", "מדברי", "סופרים", "מהיכא", "גמירי", "לה", "מבהמה", "כולה", "מילתא", "כבהמה"]
def paragraph4 : List String := ["אמר", "רבינא", "אמר", "לי", "רבין", "בר", "קיסי", "הא", "דתני", "רמי", "בר", "יחזקאל", "אין", "עיקור", "סימנין", "בעוף", "לא", "אמרן", "אלא", "במליקה", "אבל", "בשחיטה", "יש", "עיקור", "והא\"ר", "ירמיה", "אמר", "שמואל", "כל", "הכשר", "בשחיטה", "כנגדו", "בעורף", "כשר", "במליקה", "הא", "פסול", "פסול", "ההוא", "פליגא"]

def words : List String := paragraph3 ++ paragraph4
abbrev ripDisqualifies (bySlaughter isBird : Bool) : Bool := bySlaughter || !isBird

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 17).take 2 = ["אמר", "רבינא"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 26).take 3 = ["רמי", "בר", "יחזקאל"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 42).take 1 = ["ירמיה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 43).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 4 = ["מבהמה", "כולה", "מילתא", "כבהמה"]) ∧
    (ripDisqualifies true true = true ∧ ripDisqualifies false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 8 = ["לא", "אמרן", "אלא", "במליקה", "אבל", "בשחיטה", "יש", "עיקור"]) ∧
    (ripDisqualifies false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RippingTheSimanimOfABird
