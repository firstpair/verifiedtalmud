import VerifiedTalmud.Catalog
/-! 43b:5, 43b:6. In Rav Sheshet’s hypothetical, Shimon can deny Yehuda’s ownership while reserving his own claim against Levi. A less costly opponent creates an incentive even if both suits would succeed. Contrast a decisive proof of title with equally supported claims. Under the latter rule only the party already holding the land keeps it. -/
namespace Talmud.TwoMotivesToOpposeAClaim
open Catalog

def paragraph5 : List String := ["דאמר", "השני", "נוח", "לי", "הראשון", "קשה", "הימנו"]
def paragraph6 : List String := ["ואי", "בעית", "אימא", "כגון", "דאית", "ליה", "סהדי", "למר", "ואית", "ליה", "סהדי", "למר", "ואמור", "רבנן", "ארעא", "היכא", "דקיימא", "תיקום"]
def context43bp3 : List String := ["אמר", "רב", "ששת", "רישא", "בראובן", "שגזל", "שדה", "משמעון", "ומכרה", "ללוי", "ואתא", "יהודה", "וקא", "מערער", "דלא", "ליזיל", "שמעון", "לאסהיד", "ליה", "ללוי", "דניחא", "ליה", "דהדרא"]
def context43bp4 : List String := ["וכיון", "דאסהיד", "ליה", "דלוי", "הוא", "היכי", "מצי", "מפיק", "לה", "מיניה", "דאמר", "ידענא", "דהאי", "ארעא", "דלאו", "דיהודה", "היא", "ובההוא", "זכותא", "דקא", "מפיק", "לה", "מלוי", "ליפקה", "מיהודה"]
def words : List String := paragraph5 ++ paragraph6

def recoverable (equalWitnesses currentHolder : Bool) := !equalWitnesses || currentHolder

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context43bp3.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem cost (easy hard common : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (context43bp4.drop 14).take 3 = ["דלאו", "דיהודה", "היא"] ∧
     (words.drop 1).take 6 = ["השני", "נוח", "לי", "הראשון", "קשה", "הימנו"]) ∧
    (easy < hard → easy + common < hard + common) := by
  refine ⟨by decide, ?_⟩
  omega

theorem possession (tied : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 11).take 8 = ["דאית", "ליה", "סהדי", "למר", "ואית", "ליה", "סהדי", "למר"] ∧
     (words.drop 21).take 4 = ["ארעא", "היכא", "דקיימא", "תיקום"]) ∧
    ((recoverable tied true ≠ recoverable tied false ↔ tied = true)) := by
  refine ⟨by decide, ?_⟩
  cases tied <;> decide

end Talmud.TwoMotivesToOpposeAClaim
