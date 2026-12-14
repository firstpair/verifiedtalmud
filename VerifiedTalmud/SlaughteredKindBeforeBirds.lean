import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 89b:24–25. The first flag marks an offering of the slaughtered kind, the second the greater sanctity of the birds. The slaughtered kind takes precedence even so. The first flag records that they left the courtyard, the second that the blood had not yet been sprinkled. -/
namespace Talmud.SlaughteredKindBeforeBirds
open Catalog

def paragraph24 : List String := ["מעשר", "קודם", "לעופות", "כו':", "אדרבה", "עופות", "קדמי", "שכן", "קדשי", "קדשים", "אפ\"ה", "מין", "זבח", "עדיף"]
def paragraph25 : List String := ["אמר", "רבינא", "בר", "שילא", "אימורי", "קדשים", "קלים", "שיצאו", "לפני", "זריקת", "דמים", "פסולין", "ותנא", "תונא", "מפני", "שהוא", "זבח", "וישנו", "קדשי", "קדשים", "דמיו", "ואימורין"]

def words : List String := paragraph24 ++ paragraph25
abbrev titheFirst (slaughteredKind _birdsMostSacred : Bool) := slaughteredKind
abbrev disqualified (leftCourtyard beforeSprinkling : Bool) := leftCourtyard && beforeSprinkling

def inPassage (p : Person) : Bool :=
  if p = «ravina-b-sheila» then decide ((words.drop 14).take 4 = ["אמר", "רבינא", "בר", "שילא"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «ravina-b-sheila» = true ∧
     (words.drop 11).take 3 = ["מין", "זבח", "עדיף"]) ∧
    (titheFirst true m = true ∧ (titheFirst s m = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (l b : Bool) :
    (inPassage «ravina-b-sheila» = true ∧
     (words.drop 18).take 8 = ["אימורי", "קדשים", "קלים", "שיצאו", "לפני", "זריקת", "דמים", "פסולין"]) ∧
    (disqualified l b = true ↔ (l = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

end Talmud.SlaughteredKindBeforeBirds
