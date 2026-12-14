import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10a:8–9. Intent to sprinkle outside the place disqualifies although slaughter outside the place does not. The second flag marks the objection Rav Ashi raises. The Paschal offering and the sin offering. Intent outside the place applies to all offerings. -/
namespace Talmud.IntentOutsideItsPlace
open Catalog

def paragraph8 : List String := ["אלא", "אמר", "רבא", "בר", "אהילאי", "הכי", "קאמר", "ומה", "מקום", "שאם", "אמר", "הריני", "שוחט", "חוץ", "למקומו", "שהוא", "כשר", "שחטו", "על", "מנת", "לזרוק", "דמו", "חוץ", "למקומו", "פסול", "מקום", "שאם", "אמר", "הריני", "שוחט", "שלא", "לשמו", "שהוא", "פסול", "[שחטו", "ע\"מ]", "לזרוק", "דמו", "שלא", "לשמו", "אינו", "דין", "שיהא", "פסול"]
def paragraph9 : List String := ["מתקיף", "לה", "רב", "אשי", "מה", "לחוץ", "למקומו", "שכן", "נוהג", "בכל", "הזבחים", "תאמר", "בשלא", "לשמו", "שאינו", "נוהג", "אלא", "בפסח", "וחטאת"]

def words : List String := paragraph8 ++ paragraph9
abbrev inferenceStands (lenientCaseUnfit refuted : Bool) := lenientCaseUnfit && !refuted

def inPassage (p : Person) : Bool :=
  if p = «rava-b-ahilai» then decide ((words.drop 2).take 3 = ["רבא", "בר", "אהילאי"]) else
  if p = «rav-ashi» then decide ((words.drop 46).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava-b-ahilai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 40).take 4 = ["אינו", "דין", "שיהא", "פסול"]) ∧
    (inferenceStands true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p h : Nat) :
    (inPassage «rava-b-ahilai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 58).take 5 = ["שאינו", "נוהג", "אלא", "בפסח", "וחטאת"]) ∧
    (p = 1 → h = 1 → p + h = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IntentOutsideItsPlace
