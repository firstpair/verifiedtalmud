import VerifiedTalmud.Catalog
/-! 11a:8–9, 11a:17. On Abaye’s distinction a purpose-made chopping block does not raise the same objection. For a pestle, Beit Hillel permit the move to cut meat. The agreement after cutting concerns a further move without that need. Following Abaye, require the lighter salting appropriate for roasting as well as that purpose. Pot-style salting fails even with the declared intention of roasting. -/
namespace Talmud.WhenThePestleHasServedItsPurpose
open Catalog

def paragraph8 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "אין", "נוטלים", "את", "העלי", "לקצב", "עליו", "בשר", "ובית", "הלל", "מתירין", "בית", "שמאי", "אומרים", "אין", "נותנין", "את", "העור", "לפני", "הדורסן", "ולא", "יגביהנו", "אלא", "אם", "כן", "יש", "עמו", "כזית", "בשר", "ובית", "הלל", "מתירין:"]
def paragraph9 : List String := ["גמ׳", "תנא", "ושוין", "שאם", "קצב", "עליו", "בשר", "שאסור", "לטלטלו"]
def paragraph17 : List String := ["פשיטא", "לצלי", "תנן", "הא", "קמ\"ל", "דאפילו", "לצלי", "כעין", "קדרה", "אסור"]
def context11ap10 : List String := ["אמר", "אביי", "מחלוקת", "בעלי", "אבל", "בתברא", "גרמי", "דברי", "הכל", "מותר", "פשיטא", "עלי", "תנן"]
def context11ap16 : List String := ["בית", "שמאי", "אומרים", "אין", "נותנין", "את", "העור:", "תנא", "ושוין", "שמולחין", "עליו", "בשר", "לצלי", "אמר", "אביי", "לא", "שנו", "אלא", "לצלי", "אבל", "לקדרה", "לא"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph17

def moveForMeat (pestle hillel needsCut : Bool) := needsCut && (!pestle || hillel)
def salt (roasting heavy : Bool) := roasting && !heavy

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context11ap10.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem need (needed : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 10 = ["אין", "נוטלים", "את", "העלי", "לקצב", "עליו", "בשר", "ובית", "הלל", "מתירין"] ∧
     (words.drop 38).take 6 = ["שאם", "קצב", "עליו", "בשר", "שאסור", "לטלטלו"]) ∧
    ((moveForMeat true true needed ≠ moveForMeat true false needed ↔ needed = true) ∧ moveForMeat false false true = true) := by
  refine ⟨by decide, ?_⟩
  cases needed <;> decide

theorem degree (heavy : Bool) :
    (inPassage «abaye» = true ∧
     (context11ap16.drop 13).take 9 = ["אמר", "אביי", "לא", "שנו", "אלא", "לצלי", "אבל", "לקדרה", "לא"] ∧
     (words.drop 49).take 5 = ["דאפילו", "לצלי", "כעין", "קדרה", "אסור"]) ∧
    (salt true heavy ≠ salt false heavy ↔ heavy = false) := by
  refine ⟨by decide, ?_⟩
  cases heavy <;> decide

end Talmud.WhenThePestleHasServedItsPurpose
