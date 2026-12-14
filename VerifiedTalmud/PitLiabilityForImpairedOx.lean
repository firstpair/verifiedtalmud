import VerifiedTalmud.Catalog
/-! 54b:2–3. Not only a clever ox: even a deaf, imbecile or young ox that falls into a pit makes the owner liable, though one might blame its impairment. The verse speaks of an ox and not of a person, so a human who falls in does not make the owner liable. Rav Aḥa is not modeled because several catalog entries fit him. -/
namespace Talmud.PitLiabilityForImpairedOx
open Catalog

def paragraph2 : List String := ["אמר", "ר'", "ירמיה", "לא", "מבעיא", "קאמר", "לא", "מבעיא", "שור", "שהוא", "פקח", "דחייב", "אבל", "שור", "חרש", "שוטה", "וקטן", "אימא", "חרשותו", "גרמה", "לו", "קטנותו", "גרמה", "לו", "וליפטר", "קמ\"ל"]
def paragraph3 : List String := ["א\"ל", "רב", "אחא", "לרבינא", "והתניא", "נפל", "לתוכו", "בר", "דעת", "פטור", "מאי", "לאו", "שור", "בר", "דעת", "א\"ל", "לא", "אדם", "אלא", "מעתה", "אדם", "בן", "דעת", "הוא", "דפטור", "הא", "לאו", "בן", "דעת", "הוא", "דחייב", "שור", "ולא", "אדם", "כתיב"]

def words : List String := paragraph2 ++ paragraph3
abbrev liableForPit (isOx impaired : Bool) := isOx
abbrev pitLiability (isOx isHuman : Bool) := isOx && !isHuman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 1 = ["ירמיה"]) else
  if p = «ravina-(i)» then decide ((words.drop 29).take 1 = ["לרבינא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 6).take 11 = ["לא", "מבעיא", "שור", "שהוא", "פקח", "דחייב", "אבל", "שור", "חרש", "שוטה", "וקטן"]) ∧
    (liableForPit true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 57).take 4 = ["שור", "ולא", "אדם", "כתיב"]) ∧
    (pitLiability o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PitLiabilityForImpairedOx
