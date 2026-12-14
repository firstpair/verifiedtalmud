import VerifiedTalmud.Catalog
/-! 9a:6–8. Both its script and its language. The second flag marks tefillin or a mezuza; the third the permission for Greek, which does not reach them. -/
namespace Talmud.ScriptsForScrollAndTefillin
open Catalog

def paragraph6 : List String := ["אלא", "לא", "קשיא", "כאן", "במגילה", "כאן", "בספרים", "מגילה", "מ\"ט", "דכתיב", "בה", "ככתבם", "וכלשונם", "מאי", "תרגום", "שכתבו", "מקרא", "איכא"]
def paragraph7 : List String := ["אמר", "רב", "פפא", "(אסתר", "א,", "כ)", "ונשמע", "פתגם", "המלך", "רב", "נחמן", "בר", "יצחק", "אמר", "(אסתר", "א,", "כ)", "וכל", "הנשים", "יתנו", "יקר", "לבעליהן"]
def paragraph8 : List String := ["רב", "אשי", "אמר", "כי", "תניא", "ההיא", "בשאר", "ספרים", "ורבי", "יהודה", "היא", "דתניא", "תפלין", "ומזוזות", "אין", "נכתבין", "אלא", "אשורית", "ורבותינו", "התירו", "יונית"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev megillaFit (asWritten inItsLanguage : Bool) := asWritten && inItsLanguage
abbrev mayBeWritten (ashurit tefillinOrMezuza greekAllowed : Bool) := ashurit || (greekAllowed && !tefillinOrMezuza)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 19).take 2 = ["רב", "פפא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 27).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-ashi» then decide ((words.drop 40).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (w l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 2 = ["ככתבם", "וכלשונם"]) ∧
    (megillaFit w l = true ↔ w = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

theorem consequence (g t : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 52).take 9 = ["תפלין", "ומזוזות", "אין", "נכתבין", "אלא", "אשורית", "ורבותינו", "התירו", "יונית"]) ∧
    (mayBeWritten false true g = false ∧ mayBeWritten true t g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases t <;> decide

end Talmud.ScriptsForScrollAndTefillin
