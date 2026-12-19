import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35b:6. Assume continuous qualifying possession, a false purchase claim and no other defense. On the hypothesis that no protest is available, a Sura mortgage reaching three years exposes the owner even though the land should revert without payment. Rav Ashi asks about permission to eat the produce. Under Rav Zevid’s three-year distinction, an effective protest blocks the modeled inference even after the original explanation alone ceases to suffice. -/
namespace Talmud.ProtestingAConditionalPossession
open Catalog

def words : List String := ["דאי", "לא", "תימא", "הכי", "הני", "משכנתא", "דסורא", "דכתב", "בהו", "במשלם", "שניא", "אלין", "תיפוק", "ארעא", "דא", "בלא", "כסף", "אי", "כביש", "ליה", "לשטר", "משכנתא", "גביה", "ואמר", "לקוחה", "היא", "בידי", "הכי", "נמי", "דמהימן", "מתקני", "רבנן", "מידי", "דאתי", "ביה", "לידי", "פסידא", "אלא", "איבעי", "ליה", "למחויי", "הכא", "נמי", "איבעי", "ליה", "למחויי"]

def context35bp5 : List String := ["א\"ל", "רב", "אשי", "לרב", "כהנא", "אי", "לפירא", "אחתיה", "מאי", "הוה", "ליה", "למעבד", "א\"ל", "איבעי", "ליה", "למחויי"]
def context35bp4 : List String := ["חזקתן", "שלש", "שנים", "מיום", "ליום", "וכו':", "א\"ר", "אבא", "אי", "דלי", "ליה", "איהו", "גופיה", "צנא", "דפירי", "לאלתר", "הוי", "חזקה", "אמר", "רב", "זביד", "ואם", "טען", "ואמר", "לפירות", "הורדתיו", "נאמן", "והני", "מילי", "בתוך", "שלש", "אבל", "לאחר", "שלש", "לא"]
def vulnerable (duration : Nat) (suppressed protested : Bool) :=
  3 ≤ duration ∧ suppressed = true ∧ protested = false
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context35bp5.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context35bp5.drop 3).take 2 = ["לרב", "כהנא"]) else
  if p = «rav-zevid» then decide ((context35bp4.drop 19).take 2 = ["רב", "זביד"]) else
  false

theorem textualCase (t : Nat) :
    ((words.drop 4).take 3 = ["הני", "משכנתא", "דסורא"] ∧
     (words.drop 12).take 5 = ["תיפוק", "ארעא", "דא", "בלא", "כסף"] ∧
     (words.drop 17).take 5 = ["אי", "כביש", "ליה", "לשטר", "משכנתא"]) ∧
    (vulnerable t true false ↔ 3 ≤ t) := by
  refine ⟨by decide, ?_⟩
  simp [vulnerable]

theorem consequence (t : Nat) (hidden : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 37).take 9 = ["אלא", "איבעי", "ליה", "למחויי", "הכא", "נמי", "איבעי", "ליה", "למחויי"]) ∧
    (((context35bp4.drop 24).take 11 = ["לפירות", "הורדתיו", "נאמן", "והני", "מילי", "בתוך", "שלש", "אבל", "לאחר", "שלש", "לא"] ∧ (context35bp5.drop 13).take 3 = ["איבעי", "ליה", "למחויי"]) ∧ (¬ vulnerable t hidden true ∧ (vulnerable t hidden false → 3 ≤ t))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold vulnerable
  constructor
  · rintro ⟨_, _, h⟩
    contradiction
  · exact fun h => h.1

end Talmud.ProtestingAConditionalPossession
