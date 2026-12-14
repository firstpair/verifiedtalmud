import VerifiedTalmud.Catalog
/-! 26b:2–3. The explanation reported in Ḥizkiya’s name concerns a quarrel. The flags record her hearing the scribe and her supposing that her husband told him. Both the hearing and the mistaken inference are needed in this account. -/
namespace Talmud.QuarrelOverTheScribe
open Catalog

def paragraph2 : List String := ["ר'", "שבתי", "אמר", "חזקיה", "משום", "קטטה", "ור\"מ", "היא", "דאמר", "עדי", "חתימה", "כרתי"]
def paragraph3 : List String := ["ובדין", "הוא", "דאפי'", "תורף", "נמי", "לכתוב", "וזמנין", "דשמעה", "ליה", "לסופר", "דקא", "כתיב", "וסברה", "איהו", "קאמר", "ליה", "והוה", "לה", "קטטה", "בהדיה"]

def words : List String := paragraph2 ++ paragraph3
abbrev quarrel (hears thinksHusband : Bool) := hears && thinksHusband

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 3).take 1 = ["חזקיה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 4).take 2 = ["משום", "קטטה"]) ∧
    (quarrel false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h t : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 18).take 10 = ["וזמנין", "דשמעה", "ליה", "לסופר", "דקא", "כתיב", "וסברה", "איהו", "קאמר", "ליה"]) ∧
    (quarrel h t = true ↔ h = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.QuarrelOverTheScribe
