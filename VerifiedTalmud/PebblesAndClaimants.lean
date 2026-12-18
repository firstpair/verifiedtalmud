import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PebblesAndClaimants
open Catalog
set_option autoImplicit false

def challenge (p : Person) (m c n : Prop) := p=«abaye» ∧ ((m ∧ c → n))

def attribution2 : List String := ["אמר", "רב", "אושעיא", "שפיר", "עבוד", "דאחיכו", "עליה", "מאי", "שנא", "חטין", "בשעורים", "דלא", "קאמר", "להו", "דהוה", "ליה", "מין", "בשאינו", "מינו", "ומין", "בשאינו", "מינו", "בטיל", "חטין", "בחיטין", "נמי", "נהי", "דלרבי", "יהודה", "לא", "בטיל", "לרבנן", "מבטל", "בטיל"]
def attribution3 : List String := ["אמר", "ליה", "רב", "ספרא", "משה", "שפיר", "קאמרת", "ולא", "שמיע", "להו", "הא", "דאמר", "רבי", "חייא", "קטוספאה", "משמיה", "דרב", "הבורר", "צרורות", "מגרנו", "של", "חברו", "חייב", "לשלם", "לו", "דמי", "חטים"]

def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((attribution2.drop 1).take 2 = ["רב", "אושעיא"]) else
  if p = «rav-safra» then decide ((attribution3.drop 2).take 2 = ["רב", "ספרא"]) else
  if p = «rabbi-hiyya-of-ketosfaa» then decide ((attribution3.drop 12).take 3 = ["רבי", "חייא", "קטוספאה"]) else
  if p = «rav» then decide ((attribution3.drop 15).take 2 = ["משמיה", "דרב"]) else
  false

theorem gap (m c : Prop) : (participant «rav-hoshaya» = true ∧
     participant «rav-safra» = true ∧
     participant «rabbi-hiyya-of-ketosfaa» = true ∧
     participant «rav» = true) ∧
    ((challenge «abaye» m c False ∧ challenge «abaye» m c True ↔ ¬m ∨ ¬c)) := by
  refine ⟨by decide, ?_⟩
  unfold challenge at *
  grind

theorem contrast (c n : Prop) (h : challenge «abaye» True c n) (k : ¬n) : (participant «rav-hoshaya» = true ∧
     participant «rav-safra» = true ∧
     participant «rabbi-hiyya-of-ketosfaa» = true ∧
     participant «rav» = true) ∧
    (¬c ∧ ¬challenge «abaye» True True n) := by
  refine ⟨by decide, ?_⟩
  unfold challenge at *
  grind

end Talmud.PebblesAndClaimants
