import VerifiedTalmud.Catalog
/-! 15a:2–4. A true flag marks a communal offering, which the first view does not leave to die. The first was lost, replaced and then found, so two stand ready. -/
namespace Talmud.CommunalSinOfferingAfterAtonement
open Catalog

def paragraph2 : List String := ["מתני׳", "חטאת", "היחיד", "שכפרו", "בעליה", "מתה", "ושל", "צבור", "אינה", "מתה"]
def paragraph3 : List String := ["רבי", "יהודה", "אומר", "תמות", "ר\"ש", "אומר", "מה", "מצינו", "בולד", "חטאת", "ובתמורת", "חטאת", "ובחטאת", "שמתו", "בעליה", "דברים", "אמורים", "ביחיד", "ולא", "בצבור", "אף", "שכפרו", "בעליה", "ועיברה", "שנתה", "ביחיד", "דברים", "אמורים", "ולא", "בציבור"]
def paragraph4 : List String := ["גמ׳", "ת\"ר", "מהו", "אומר", "(ויקרא", "ד,", "לב)", "חטאת", "יביא", "מנין", "למקדיש", "חטאתו", "ואבדה", "והפריש", "אחרת", "תחתיה", "ונמצאת", "הראשונה", "קיימת", "והרי", "שתיהן", "עומדות", "מנין", "שאיזו", "מהן", "שירצה", "יביא", "ת\"ל", "חטאת", "יכול", "יביא", "שתיהן", "ת\"ל", "יביאנה", "אחת", "ולא", "שתים"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev dies (communal : Bool) := !communal
abbrev diesYehuda (communal : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 4 = ["רבי", "יהודה", "אומר", "תמות"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 4 = ["רבי", "יהודה", "אומר", "תמות"]) ∧
    (dies c = diesYehuda c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (ready brought : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 73).take 4 = ["יביאנה", "אחת", "ולא", "שתים"]) ∧
    (ready = 2 → brought = 1 → brought < ready) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CommunalSinOfferingAfterAtonement
