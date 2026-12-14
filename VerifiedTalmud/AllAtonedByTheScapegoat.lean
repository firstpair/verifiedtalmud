import VerifiedTalmud.Catalog
/-! 61a:3–4. The baraita reads the Holy of Holies, the Sanctuary, the altar and the courtyards, one each. The first flag marks Rabbi Yehuda’s view, the second other transgressions apart from impurity of the Temple; for those all are atoned by the scapegoat. -/
namespace Talmud.AllAtonedByTheScapegoat
open Catalog

def paragraph3 : List String := ["וכן", "בהיכל", "וכן", "במזבח", "וכו'", "ת\"ר", "(ויקרא", "טז,", "לג)", "וכפר", "את", "מקדש", "הקודש", "זה", "לפני", "ולפנים", "אהל", "מועד", "זה", "היכל", "מזבח", "כמשמעו", "יכפר", "אלו", "עזרות"]
def paragraph4 : List String := ["הכהנים", "כמשמען", "עם", "הקהל", "אלו", "ישראל", "יכפר", "אלו", "הלוים", "הושוו", "כולן", "לכפרה", "אחת", "שכולן", "מתכפרין", "בשעיר", "המשתלח", "בשאר", "עבירות", "דברי", "ר'", "יהודה"]

def words : List String := paragraph3 ++ paragraph4
abbrev places (inner sanctuary altar courts : Nat) : Nat := inner + sanctuary + altar + courts
abbrev sameAtonement (yehudaView otherSins : Bool) := yehudaView && otherSins

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 44).take 3 = ["דברי", "ר'", "יהודה"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 7 = ["וכפר", "את", "מקדש", "הקודש", "זה", "לפני", "ולפנים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → places a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold places
  omega

theorem consequence (v o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 10 = ["הושוו", "כולן", "לכפרה", "אחת", "שכולן", "מתכפרין", "בשעיר", "המשתלח", "בשאר", "עבירות"]) ∧
    (sameAtonement true true = true ∧ sameAtonement v false = false ∧ sameAtonement false o = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases o <;> decide

end Talmud.AllAtonedByTheScapegoat
