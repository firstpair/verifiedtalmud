import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29b:1–2. The flags mark whether the date falls in Av or in Adar. Other months are left open. Count palms and linen garments from the first teaching and the apple field from the second. -/
namespace Talmud.AvAdarLitigation
open Catalog

def paragraph1 : List String := ["אמר", "רב", "פפא", "הלכך", "בר", "ישראל", "דאית", "ליה", "דינא", "בהדי", "נכרי", "לישתמיט", "מיניה", "באב", "דריע", "מזליה", "ולימצי", "נפשיה", "באדר", "דבריא", "מזליה"]
def paragraph2 : List String := ["(ירמיהו", "כט,", "יא)", "לתת", "לכם", "אחרית", "ותקוה", "אמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב", "אלו", "דקלים", "וכלי", "פשתן", "(בראשית", "כז,", "כז)", "ויאמר", "ראה", "ריח", "בני", "כריח", "שדה", "אשר", "ברכו", "ה'", "אמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב", "כריח", "שדה", "של", "תפוחים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev advisable (av adar : Bool) := adar && !av

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rav-yehudah-b-rav-shmuel-b-shilat» then decide ((words.drop 30).take 6 = ["יהודה", "בריה", "דרב", "שמואל", "בר", "שילת"]) else
  if p = «rav» then decide ((words.drop 36).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 10 = ["לישתמיט", "מיניה", "באב", "דריע", "מזליה", "ולימצי", "נפשיה", "באדר", "דבריא", "מזליה"]) ∧
    (advisable a d = true ↔ a = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (n m : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 4 = ["אלו", "דקלים", "וכלי", "פשתן"] ∧
     (words.drop 64).take 4 = ["כריח", "שדה", "של", "תפוחים:"]) ∧
    (n = 2 → m = 1 → n + m = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AvAdarLitigation
