import VerifiedTalmud.Catalog
/-! 75b:2–3. The first flag marks the view that the whole vat is impure, the second the touched cluster and its surroundings. Rabbi and Rabbi Ḥiyya dispute; by one only the touched part is impure, by the other the whole vat. The first flag marks the place it touched, the second flowing liquid. Only the place of contact is impure, unless liquid was flowing, which renders all impure. -/
namespace Talmud.ClusterOrTheWholeVat
open Catalog

def paragraph2 : List String := ["איתמר", "עם", "הארץ", "שהושיט", "ידו", "לגת", "ונגע", "באשכולות", "רבי", "ורבי", "חייא", "חד", "אמר", "אשכול", "וכל", "סביבותיו", "טמאין", "וכל", "הגת", "כולה", "טהורה", "וחד", "אמר", "כל", "הגת", "כולה", "נמי", "טמאה"]
def paragraph3 : List String := ["ולמ\"ד", "אשכול", "וכל", "סביבותיו", "טמאים", "וכל", "הגת", "כולה", "טהורה", "מאי", "שנא", "מהא", "דתנן", "שרץ", "שנמצא", "ברחים", "אינו", "מטמא", "אלא", "מקום", "מגעו", "ואם", "היה", "משקין", "מהלך", "הכל", "טמא"]

def words : List String := paragraph2 ++ paragraph3
abbrev vatImpure (wholeVatView touchedPart : Bool) := wholeVatView || touchedPart
abbrev millImpure (atContact liquidsFlow : Bool) := atContact || liquidsFlow

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 3 = ["רבי", "ורבי", "חייא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 9).take 2 = ["ורבי", "חייא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 13).take 8 = ["אשכול", "וכל", "סביבותיו", "טמאין", "וכל", "הגת", "כולה", "טהורה"]) ∧
    (vatImpure false true = true ∧ vatImpure false false = false ∧ vatImpure true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 41).take 8 = ["שרץ", "שנמצא", "ברחים", "אינו", "מטמא", "אלא", "מקום", "מגעו"]) ∧
    (millImpure true l = true ∧ millImpure false true = true ∧ millImpure false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ClusterOrTheWholeVat
