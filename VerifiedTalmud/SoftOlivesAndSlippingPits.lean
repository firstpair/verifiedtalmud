import VerifiedTalmud.Catalog
/-! 40b:5–6. The first flag says they are soft, the second that the softness comes from their oil. One might fear a gentile poured wine on them, but they softened from their own oil, so there is nothing to suspect. Any olive whose pit slips out when one grasps it. The first flag says it is grasped, the second that the pit slips out. Rabbi Yosei is the Tanna of the mishna, rabbi-yose-b-chalafta. -/
namespace Talmud.SoftOlivesAndSlippingPits
open Catalog

def paragraph5 : List String := ["וזיתי", "גלוסקאות", "המגולגלין:", "פשיטא", "לא", "נצרכא", "אע\"ג", "דרפי", "טובא", "מהו", "דתימא", "חמרא", "רמא", "בהו", "קמ\"ל", "הני", "מחמת", "מישחא", "הוא", "דרפו:"]
def paragraph6 : List String := ["ורבי", "יוסי", "אומר", "שלחין", "אסורין:", "היכי", "דמי", "שלחין", "א\"ר", "יוסי", "בר", "חנינא", "כל", "שאוחזו", "בידו", "וגרעינתו", "נשמטת:"]

def words : List String := paragraph5 ++ paragraph6
abbrev suspectWine (soft softenedByOil : Bool) : Bool := soft && !softenedByOil
abbrev overripe (grasped pitSlips : Bool) : Bool := grasped && pitSlips

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 3 = ["ורבי", "יוסי", "אומר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 29).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 15).take 4 = ["הני", "מחמת", "מישחא", "הוא"]) ∧
    (suspectWine s true = false ∧ suspectWine true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 32).take 4 = ["כל", "שאוחזו", "בידו", "וגרעינתו"]) ∧
    (overripe true true = true ∧ overripe g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SoftOlivesAndSlippingPits
